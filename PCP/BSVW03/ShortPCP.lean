import PCP.BSVW03.LocallyTestableCodes
import PCP.BSVW03.ThreeProver.Completeness
import PCP.BSVW03.Structured.OuterCompleteness
import PCP.BSVW03.ThreeProver.Theorem61Parameters
import PCP.BGHSV05.Theorem26.RandPadding
import PCP.BGHSV04.Claim85.AGHPBinary
import PCP.LDT.SubspaceListDecoding
import PCP.MRTwoQuery.Theorem67Prerequisites
import PCP.HarshaSudan.PlanePointTest
import PCP.HarshaSudan.PCPClass
import PCP.Verifier.Query
import PCP.Verifier.ThreeSAT

/-!
# Short PCPs: Theorems 6.1 and 6.2 of Ben-Sasson–Sudan–Vadhan–Wigderson

Section 6 ("Short PCPs") of Ben-Sasson, Sudan, Vadhan and Wigderson, *Randomness-efficient Low
Degree Tests and Short PCPs via Epsilon-Biased Sets* (STOC'03; BSVW03 below), states the paper's
two main results. The section is a sketch: "In this section we sketch the short PCPs derived from
the efficient low degree test of section 4", relying "heavily on the constructions given in [18]"
(Harsha–Sudan, *Small PCPs with low query complexity*), and closes with "Details of the proofs
are deferred to the full version".

This file proves **Theorem 6.1** (a randomness-efficient three-prover one-round proof system for
`SAT`) and **Theorem 6.2** (short PCPs, restated as Theorem 1.1 of the introduction).

* Theorem 6.1 (`theorem6_1`): the structured three-prover verifier
  `structuredThreeProverOuterAccepts` is presented with finite question and answer alphabets
  (answers are tagged by prover and encoded as bit strings), its random tape is reindexed as
  exactly `theorem61RandomBits n` coins, and the randomness and answer-length bounds are proved.
* Theorem 6.2 (`theorem6_2`): the verifier supplied by `PCP.MRTwoQuery.theorem6_main` is
  normalized: alphabet symbols are expanded into bits, query counts and proof lengths are padded,
  and its finite random tape is presented over a sufficiently large power of two using balanced
  padding. That theorem rests on the short-PCP seed of Dinur's Lemma 8.3
  (`PCP.Dinur.ConstraintGraph.RoutedPrep1.combpcpLemma83_shortPCPSeed`), which combines the
  Ben-Sasson–Sudan PCP (`benSassonSudan_main`) with Dinur's short-PCP composition
  (`shortPCPComposition_main`).

## Formalization choices

* **Three-prover one-round MIP.** The library has no generic multi-prover interactive-proof
  interface (`PCP.ProjectionLabelCover` is a two-query projection test, not a `p`-prover
  one-round protocol), so `ProverOneRound` below is a minimal structure capturing what the
  paper's `MIP_{c,s}[p,r,a]` notation names: `p` provers, each answering a single question
  derived only from public randomness and the statement (no inter-prover communication, one
  round), with fixed randomness, question and answer types.
* **Short PCPs.** Theorem 6.2 is stated against `PCP.QueryPCPVerifier`, whose
  `proofSize`/`answerBits`/`queryCount` fields express the paper's randomness and query bounds.
  We fix `answerBits := 1`, the binary-alphabet convention implicit in the paper's
  `PCP_{s}[r,q]` notation ("`L ∈ PCP_s[r,q]` means `L` has PCP proofs with perfect completeness,
  soundness `s`, randomness `r` and query complexity `q`"; no alphabet parameter is mentioned).
* **Polynomial-time constructibility.** As in `PCP.BSVW03.LocallyTestableCodes`, there is no
  computability model tying `acceptLocal`/`decide` to a bounded-time procedure reading only the
  declared query positions. Both fields are arbitrary `Prop`-valued functions of the full
  statement, randomness and local answers, so nothing prevents them from ignoring the local
  answers and consulting satisfiability directly. This is a limitation of
  `QueryPCPVerifier`/`PCPVerifier` throughout the library; the content of these theorems is the
  quantitative combination of near-optimal randomness `r(n)`, constant query complexity, and
  perfect completeness with bounded soundness, simultaneously at those parameters.
-/

namespace PCP.BSVW03
section

open PCP

noncomputable section

/-- A `p`-prover, one-round multi-prover interactive proof system (the paper's
`MIP_{c,s}[p,r,a]` notation, Section 6). Each prover answers a
single question, derived from the shared public randomness and the statement,
with no communication between provers (one round). -/
structure ProverOneRound (p : ℕ) (Stmt Rand Question Answer : Type*) where
  /-- The question sent to prover `i` under statement `φ` and randomness `r`. -/
  query : Fin p → Stmt → Rand → Question
  /-- The verifier's local decision given the statement, randomness, and every
  prover's answer. -/
  decide : Stmt → Rand → (Fin p → Answer) → Prop

namespace ProverOneRound

variable {p : ℕ} {Stmt Rand Question Answer : Type*} [Fintype Rand]

/-- A (deterministic, one-shot) strategy for every prover. -/
abbrev Strategy (p : ℕ) (Question Answer : Type*) := Fin p → Question → Answer

/-- Whether a fixed strategy profile makes the verifier accept on a given
random string. -/
def accepts (V : ProverOneRound p Stmt Rand Question Answer)
    (φ : Stmt) (strat : Strategy p Question Answer) (r : Rand) : Prop :=
  V.decide φ r (fun i => strat i (V.query i φ r))

/-- Acceptance probability of a fixed strategy profile. -/
def acceptanceProb (V : ProverOneRound p Stmt Rand Question Answer)
    (φ : Stmt) (strat : Strategy p Question Answer) : ℝ :=
  Probability.eventProb fun r : Rand => V.accepts φ strat r

/-- Reindex the shared random tape along an equivalence, without changing the questions or
answers seen by any prover. -/
def reindexRandomness {Rand' : Type*}
    (V : ProverOneRound p Stmt Rand Question Answer) (e : Rand' ≃ Rand) :
    ProverOneRound p Stmt Rand' Question Answer where
  query := fun i φ r => V.query i φ (e r)
  decide := fun φ r answers => V.decide φ (e r) answers

omit [Fintype Rand] in
@[simp] theorem reindexRandomness_accepts {Rand' : Type*}
    (V : ProverOneRound p Stmt Rand Question Answer) (e : Rand' ≃ Rand)
    (φ : Stmt) (strat : Strategy p Question Answer) (r : Rand') :
    (V.reindexRandomness e).accepts φ strat r ↔ V.accepts φ strat (e r) := by
  rfl

/-- Uniform acceptance probability is invariant under exact random-tape reindexing. -/
theorem reindexRandomness_acceptanceProb {Rand' : Type*} [Fintype Rand']
    (V : ProverOneRound p Stmt Rand Question Answer) (e : Rand' ≃ Rand)
    (φ : Stmt) (strat : Strategy p Question Answer) :
    (V.reindexRandomness e).acceptanceProb φ strat = V.acceptanceProb φ strat := by
  unfold acceptanceProb
  refine Probability.eventProb_equiv e _ _ ?_
  intro r
  rfl

/-- Completeness: valid statements admit a strategy profile accepted with
probability at least `c`. -/
def CompletenessAtLeast (V : ProverOneRound p Stmt Rand Question Answer)
    (c : ℝ) (Valid : Stmt → Prop) : Prop :=
  ∀ φ, Valid φ → ∃ strat : Strategy p Question Answer, c ≤ V.acceptanceProb φ strat

/-- Soundness: invalid statements are accepted by every strategy profile with
probability at most `s`. -/
def SoundnessAtMost (V : ProverOneRound p Stmt Rand Question Answer)
    (s : ℝ) (Valid : Stmt → Prop) : Prop :=
  ∀ φ, ¬ Valid φ → ∀ strat : Strategy p Question Answer, V.acceptanceProb φ strat ≤ s

end ProverOneRound

/-- A randomness-efficient `3`-prover, one-round MIP family for `SAT`, matching
Theorem 6.1's `MIP_{1,1-γ}[3,r,a]` membership: perfect completeness, soundness
`1 - γ` for a fixed `γ > 0`, randomness `r(n)`, and answer length `a(n)`. -/
structure MIPFamily where
  /-- The soundness gap `γ` (fixed, independent of `n`). -/
  gamma : ℝ
  gamma_pos : 0 < gamma
  gamma_le_one : gamma ≤ 1
  /-- Randomness `r(n)`: the verifier for size `n` reads `randomBits n` coins (its random type
  is `Fin (2 ^ randomBits n)`). -/
  randomBits : ℕ → ℕ
  /-- Answer length `a(n)` in bits: the answer type is `Fin (2 ^ answerBits n)`. -/
  answerBits : ℕ → ℕ
  Question : ℕ → Type
  verifier : ∀ n : ℕ,
    ProverOneRound 3 (SizedThreeSAT n) (Fin (2 ^ randomBits n))
      (Question n) (Fin (2 ^ answerBits n))
  completeness : ∀ n : ℕ,
    (verifier n).CompletenessAtLeast 1 sizedThreeSATSatisfiable
  soundness : ∀ n : ℕ,
    (verifier n).SoundnessAtMost (1 - gamma) sizedThreeSATSatisfiable
  randomBits_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (randomBits n : ℝ) ≤
      PCP.logInputSize n + C * sqrtLog n * Real.log (PCP.logInputSize n + 2)
  answerBits_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (answerBits n : ℝ) ≤ Real.rpow 2 (C * sqrtLog n)

/-! ## The random tape as a bit string -/

/-- Over a binary extension field `GaloisField 2 f`, the structured verifier's random tape has
exactly `2 + (m + 2) f + 2 r` bits: two test-selection bits, `m + 2` field elements, and the two
field elements of the Alon–Goldreich–Håstad–Peralta (AGHP) small-bias seed. -/
theorem card_threeProverOuterRandomness_galois
    {f r m : ℕ} (hf : f ≠ 0) (hr : r ≠ 0) :
    Fintype.card (ThreeProverOuterRandomness (GaloisField 2 f) m
      (GaloisField 2 r × GaloisField 2 r)) =
      2 ^ (2 + (m + 2) * f + 2 * r) := by
  simp only [ThreeProverOuterRandomness, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin,
    PCP.BGHSV04.galoisField_binary_card hf, PCP.BGHSV04.galoisField_binary_card hr]
  have hexp : 2 + (m + 2) * f + 2 * r =
      f * (m + 1) + (r + r + f) + 2 := by ring
  rw [hexp]
  simp only [pow_add]
  norm_num
  ring

/-- The structured verifier's random tape, identified with `Fin (2 ^ bits)` for the bit count of
`card_threeProverOuterRandomness_galois`. -/
def threeProverOuterRandomnessEquivFin
    {f r m : ℕ} (hf : f ≠ 0) (hr : r ≠ 0) :
    ThreeProverOuterRandomness (GaloisField 2 f) m
        (GaloisField 2 r × GaloisField 2 r) ≃
      Fin (2 ^ (2 + (m + 2) * f + 2 * r)) :=
  (Fintype.equivFin _).trans
    (finCongr (card_threeProverOuterRandomness_galois hf hr))

/-! ## Finite presentation of the three-prover verifier -/

/-- The type of bounded-degree univariate answers is finite: it is the subtype of the
coefficient enumeration `degreeLEFinset`. -/
noncomputable instance boundedOriginLinePolynomialFintype
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Fintype (BoundedOriginLinePolynomial F d) :=
  Fintype.ofFinset (p := {p : Polynomial F | p.natDegree ≤ d}) (degreeLEFinset F d) (fun _ =>
    ⟨natDegree_le_of_mem_degreeLEFinset, mem_degreeLEFinset⟩)

/-- The type of bounded-degree bivariate answers is finite, because bounded total degree gives a
finite coefficient support over a finite field. -/
noncomputable instance boundedClauseSurfacePolynomialFintype
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : ℕ) :
    Fintype (BoundedClauseSurfacePolynomial F D) :=
  Set.Finite.fintype (PCP.setOf_totalDegree_le_finite (F := F) (m := 2) D)

/-- The common tagged answer alphabet. The three summands are the answers of the point, line
and surface provers respectively. -/
abbrev ThreeProverFiniteAnswer (F : Type*) [Field F] (d D : ℕ) :=
  F ⊕ BoundedOriginLinePolynomial F d ⊕ BoundedClauseSurfacePolynomial F D

/-- The number of bits needed to inject the tagged answer alphabet into bit strings,
`⌈log₂ |ThreeProverFiniteAnswer F d D|⌉`. -/
def threeProverFiniteAnswerBits
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d D : ℕ) : ℕ :=
  Nat.clog 2 (Fintype.card (ThreeProverFiniteAnswer F d D))

/-- Inject a tagged answer into `Fin (2 ^ threeProverFiniteAnswerBits F d D)`. -/
def encodeThreeProverFiniteAnswer
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d D : ℕ}
    (answer : ThreeProverFiniteAnswer F d D) :
    Fin (2 ^ threeProverFiniteAnswerBits F d D) :=
  Fin.castLE (Nat.le_pow_clog (by norm_num) _) (Fintype.equivFin _ answer)

/-- Decode the image of `encodeThreeProverFiniteAnswer`; unused bit strings decode to the
point answer zero. -/
def decodeThreeProverFiniteAnswer
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d D : ℕ}
    (code : Fin (2 ^ threeProverFiniteAnswerBits F d D)) :
    ThreeProverFiniteAnswer F d D :=
  if hcode : code.val < Fintype.card (ThreeProverFiniteAnswer F d D) then
    (Fintype.equivFin _).symm ⟨code.val, hcode⟩
  else
    Sum.inl 0

/-- Decoding is a left inverse of the finite-answer encoding. -/
@[simp] theorem decodeThreeProverFiniteAnswer_encode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d D : ℕ}
    (answer : ThreeProverFiniteAnswer F d D) :
    decodeThreeProverFiniteAnswer (encodeThreeProverFiniteAnswer answer) = answer := by
  rw [decodeThreeProverFiniteAnswer]
  split
  · rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rfl
  · rename_i h
    exact False.elim (h (by
      change (Fintype.equivFin (ThreeProverFiniteAnswer F d D) answer).val <
        Fintype.card (ThreeProverFiniteAnswer F d D)
      exact (Fintype.equivFin _ answer).isLt))

/-- The common tagged question alphabet.  Each prover's strategy is defined on the whole sum,
but the verifier sends role `0`, `1`, and `2` only the corresponding summand. -/
abbrev ThreeProverFiniteQuestion
    {F : Type*} [Field F] {m : ℕ} {Y : Type*}
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction) :=
  (Fin (m + 1) → F) ⊕ ThreeProverLineQuestion L ⊕ (Fin m → F)

/-- The geometric origin-line question determined by a raw sampled direction. -/
def originLineQuestionOfDirection
    {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (z : Fin m → F) : OriginLineQuestion F m :=
  if hz : z = 0 then Sum.inl () else Sum.inr (Projectivization.mk F z hz)

/-- Read a point-prover answer from the tagged alphabet, defaulting to zero on a wrong tag. -/
def threeProverPointAnswer
    {F : Type*} [Field F] {d D : ℕ} : ThreeProverFiniteAnswer F d D → F
  | Sum.inl a => a
  | Sum.inr _ => 0

/-- Read a line-prover answer from the tagged alphabet, defaulting to the zero polynomial on a
wrong tag. -/
def threeProverLineAnswer
    {F : Type*} [Field F] {d D : ℕ} :
    ThreeProverFiniteAnswer F d D → BoundedOriginLinePolynomial F d
  | Sum.inr (Sum.inl p) => p
  | _ => ⟨0, by simp⟩

/-- Read a surface-prover answer from the tagged alphabet, defaulting to the zero polynomial on
a wrong tag. -/
def threeProverSurfaceAnswer
    {F : Type*} [Field F] {d D : ℕ} :
    ThreeProverFiniteAnswer F d D → BoundedClauseSurfacePolynomial F D
  | Sum.inr (Sum.inr p) => p
  | _ => ⟨0, by simp⟩

/-- The three questions sent on one random tape. In the clause test, the point question is the
ruled-surface point `Q_x(u,v)`, not the ambient tuple used to obtain `x = Fin.tail z` and
`u = z 0`. Questions to a prover the test does not use are fixed dummies. -/
def threeProverFiniteQuestions
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (randomness : ThreeProverOuterRandomness F m Y) :
    Fin 3 → ThreeProverFiniteQuestion L :=
  let outer := randomness.1
  let inner := randomness.2.1
  let z := randomness.2.2.1
  let y := randomness.2.2.2.1
  let v := randomness.2.2.2.2
  ![
    if outer then
      Sum.inl (clauseSurfacePoint lineTag fs rhoHat (Fin.tail z) (z 0) v)
    else
      Sum.inl z,
    if outer then
      Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))
    else if inner then
      Sum.inr (Sum.inl (Sum.inr (originLineQuestionOfDirection z)))
    else
      Sum.inr (Sum.inl (Sum.inl (L.through z y))),
    if outer then
      Sum.inr (Sum.inr (Fin.tail z))
    else
      Sum.inr (Sum.inr 0)]

/-- The three-prover verifier `threeProverOuterAccepts` with finite tagged question and answer
alphabets, on the same random tape. The statement enters the local decision only through its
constraint. -/
def threeProverFiniteVerifier
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : Stmt → (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop) :
    ProverOneRound 3 Stmt (ThreeProverOuterRandomness F m Y)
      (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D)) where
  query := fun i _ randomness =>
    threeProverFiniteQuestions L lineTag fs rhoHat randomness i
  decide := fun phi randomness answers =>
    threeProverOuterAccepts L lineTag fs hs rhoHat (constraint phi)
      (fun _ => threeProverPointAnswer
        (decodeThreeProverFiniteAnswer (answers 0)))
      (fun _ => threeProverLineAnswer
        (decodeThreeProverFiniteAnswer (answers 1)))
      (fun _ => threeProverSurfaceAnswer
        (decodeThreeProverFiniteAnswer (answers 2)))
      randomness

/-- The point oracle induced by prover zero of an arbitrary finite strategy profile. -/
def threeProverPointOracleOfStrategy
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction)
    (strat : ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D))) :
    (Fin (m + 1) → F) → F := fun z =>
  threeProverPointAnswer
    (decodeThreeProverFiniteAnswer (strat 0 (Sum.inl z)))

/-- The bounded line oracle induced by prover one of an arbitrary finite strategy profile. -/
def threeProverLineOracleOfStrategy
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction)
    (strat : ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D))) :
    ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d := fun q =>
  threeProverLineAnswer
    (decodeThreeProverFiniteAnswer (strat 1 (Sum.inr (Sum.inl q))))

/-- The bounded surface oracle induced by prover two of an arbitrary finite strategy profile. -/
def threeProverSurfaceOracleOfStrategy
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction)
    (strat : ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D))) :
    (Fin m → F) → BoundedClauseSurfacePolynomial F D := fun x =>
  threeProverSurfaceAnswer
    (decodeThreeProverFiniteAnswer (strat 2 (Sum.inr (Sum.inr x))))

/-- For every finite strategy profile and every random tape, the finite verifier accepts exactly
when `threeProverOuterAccepts` accepts the three oracles decoded from the strategy. -/
theorem threeProverFiniteVerifier_accepts_iff
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : Stmt → (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (phi : Stmt)
    (strat : ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D)))
    (randomness : ThreeProverOuterRandomness F m Y) :
    (threeProverFiniteVerifier L lineTag fs hs rhoHat constraint).accepts
        phi strat randomness ↔
      threeProverOuterAccepts L lineTag fs hs rhoHat (constraint phi)
        (threeProverPointOracleOfStrategy L strat)
        (threeProverLineOracleOfStrategy L strat)
        (threeProverSurfaceOracleOfStrategy L strat) randomness := by
  rcases randomness with ⟨outer, inner, z, y, v⟩
  cases outer <;> cases inner
  · rfl
  · by_cases hz : z = 0
    · simp [ProverOneRound.accepts, threeProverFiniteVerifier,
        threeProverFiniteQuestions, threeProverPointOracleOfStrategy,
        threeProverLineOracleOfStrategy, threeProverOuterAccepts,
        geometricOriginPolynomial, originPolynomialOfProjectiveOracle,
        originLineQuestionOfDirection, hz]
    · simp [ProverOneRound.accepts, threeProverFiniteVerifier,
        threeProverFiniteQuestions, threeProverPointOracleOfStrategy,
        threeProverLineOracleOfStrategy, threeProverOuterAccepts,
        geometricOriginPolynomial, originPolynomialOfProjectiveOracle,
        originLineQuestionOfDirection, hz]
  · rfl
  · rfl

/-- The acceptance probability of a finite strategy profile equals the acceptance probability of
`threeProverOuterAccepts` on its three decoded oracles. -/
theorem threeProverFiniteVerifier_acceptanceProb_eq
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : Stmt → (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (phi : Stmt)
    (strat : ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D))) :
    (threeProverFiniteVerifier L lineTag fs hs rhoHat constraint).acceptanceProb phi strat =
      Probability.eventProb (threeProverOuterAccepts L lineTag fs hs rhoHat (constraint phi)
        (threeProverPointOracleOfStrategy L strat)
        (threeProverLineOracleOfStrategy L strat)
        (threeProverSurfaceOracleOfStrategy L strat)) := by
  unfold ProverOneRound.acceptanceProb
  congr 1
  funext randomness
  exact propext (threeProverFiniteVerifier_accepts_iff
    L lineTag fs hs rhoHat constraint phi strat randomness)

/-- Encode three oracles (point, line, surface) as a finite strategy profile. Each prover answers
only questions with its own tag; questions with another tag receive the encoded point zero. -/
def encodeThreeProverStrategy
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D) :
    ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D)) :=
  ![
    fun q => match q with
      | Sum.inl z => encodeThreeProverFiniteAnswer (Sum.inl (pointOracle z))
      | Sum.inr _ => encodeThreeProverFiniteAnswer (Sum.inl 0),
    fun q => match q with
      | Sum.inr (Sum.inl line) =>
          encodeThreeProverFiniteAnswer (Sum.inr (Sum.inl (lineOracle line)))
      | _ => encodeThreeProverFiniteAnswer (Sum.inl 0),
    fun q => match q with
      | Sum.inr (Sum.inr x) =>
          encodeThreeProverFiniteAnswer (Sum.inr (Sum.inr (surfaceOracle x)))
      | _ => encodeThreeProverFiniteAnswer (Sum.inl 0)]

/-- Decoding the encoded point strategy recovers the original point oracle. -/
@[simp] theorem threeProverPointOracleOfStrategy_encode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D) :
    threeProverPointOracleOfStrategy L
      (encodeThreeProverStrategy L pointOracle lineOracle surfaceOracle) = pointOracle := by
  funext z
  simp [threeProverPointOracleOfStrategy, encodeThreeProverStrategy,
    threeProverPointAnswer]

/-- Decoding the encoded line strategy recovers the original bounded line oracle. -/
@[simp] theorem threeProverLineOracleOfStrategy_encode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D) :
    threeProverLineOracleOfStrategy L
      (encodeThreeProverStrategy L pointOracle lineOracle surfaceOracle) = lineOracle := by
  funext line
  simp [threeProverLineOracleOfStrategy, encodeThreeProverStrategy,
    threeProverLineAnswer]

/-- Decoding the encoded surface strategy recovers the original bounded surface oracle. -/
@[simp] theorem threeProverSurfaceOracleOfStrategy_encode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d D : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D) :
    threeProverSurfaceOracleOfStrategy L
      (encodeThreeProverStrategy L pointOracle lineOracle surfaceOracle) = surfaceOracle := by
  funext x
  simp [threeProverSurfaceOracleOfStrategy, encodeThreeProverStrategy,
    threeProverSurfaceAnswer]

/-- Encoding three oracles as a finite strategy preserves acceptance on every random tape. -/
theorem threeProverFiniteVerifier_encode_accepts_iff
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : Stmt → (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (phi : Stmt) (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedClauseSurfacePolynomial F D)
    (randomness : ThreeProverOuterRandomness F m Y) :
    (threeProverFiniteVerifier L lineTag fs hs rhoHat constraint).accepts phi
        (encodeThreeProverStrategy L pointOracle lineOracle surfaceOracle) randomness ↔
      threeProverOuterAccepts L lineTag fs hs rhoHat (constraint phi)
        pointOracle lineOracle surfaceOracle randomness := by
  rw [threeProverFiniteVerifier_accepts_iff]
  simp

/-- If the polynomial satisfies every algebraized constraint, the finite verifier accepts the
encoded honest polynomial strategies on every random tape. -/
theorem threeProverFiniteVerifier_honest_accepts
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : Stmt → (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (phi : Stmt) (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (hall : ∀ x, clauseConstraintSatisfiedBy fs hs rhoHat (constraint phi) P x)
    (randomness : ThreeProverOuterRandomness F m Y) :
    (threeProverFiniteVerifier L lineTag fs hs rhoHat constraint).accepts phi
      (encodeThreeProverStrategy L (fun z => MvPolynomial.eval z P)
        (honestThreeProverLineOracle L P hP)
        (honestClauseSurfaceOracle lineTag fs rhoHat P hP)) randomness := by
  rw [threeProverFiniteVerifier_encode_accepts_iff]
  exact threeProverOuter_honest_accepts L lineTag fs hs rhoHat
    (constraint phi) P hP hall randomness

/-- Perfect completeness of the finite verifier: the encoded honest strategies are accepted with
probability `1`. -/
theorem threeProverFiniteVerifier_honest_acceptanceProb_eq_one
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m h d : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (lineTag : ClauseSurfaceLine m ↪ F) (fs : Fin (m + 2) → F)
    (hs : Fin h → F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (constraint : Stmt → (Fin m → F) → (PCP.HarshaSudan.QueryIdx m h → F) → Prop)
    (phi : Stmt) (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (hall : ∀ x, clauseConstraintSatisfiedBy fs hs rhoHat (constraint phi) P x) :
    (threeProverFiniteVerifier L lineTag fs hs rhoHat constraint).acceptanceProb phi
      (encodeThreeProverStrategy L (fun z => MvPolynomial.eval z P)
        (honestThreeProverLineOracle L P hP)
        (honestClauseSurfaceOracle lineTag fs rhoHat P hP)) = 1 := by
  rw [threeProverFiniteVerifier_acceptanceProb_eq]
  simp only [threeProverPointOracleOfStrategy_encode,
    threeProverLineOracleOfStrategy_encode, threeProverSurfaceOracleOfStrategy_encode]
  exact threeProverOuter_honest_acceptanceProb_eq_one L lineTag fs hs rhoHat
    (constraint phi) P hP hall

/-! ## Finite presentation of the structured three-prover verifier -/

/-- The three questions sent by the structured verifier on one random tape. The local test asks
the point prover at the grouped surface point itself. -/
def structuredThreeProverFiniteQuestions
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m : ℕ} {Y : Type*} {direction : Y → (Fin (m + 1) → F)}
    (L : LineSystem direction) (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F)
    (randomness : ThreeProverOuterRandomness F m Y) :
    Fin 3 → ThreeProverFiniteQuestion L :=
  let outer := randomness.1
  let inner := randomness.2.1
  let z := randomness.2.2.1
  let y := randomness.2.2.2.1
  let v := randomness.2.2.2.2
  ![
    if outer then
      Sum.inl (structuredConstraintSurfacePoint basis hhf hm hhh hl
        lineTag fs (Fin.tail z) (z 0) v)
    else
      Sum.inl z,
    if outer then
      Sum.inr (Sum.inl (Sum.inr (Sum.inl ())))
    else if inner then
      Sum.inr (Sum.inl (Sum.inr (originLineQuestionOfDirection z)))
    else
      Sum.inr (Sum.inl (Sum.inl (L.through z y))),
    if outer then
      Sum.inr (Sum.inr (Fin.tail z))
    else
      Sum.inr (Sum.inr 0)]

/-- The structured verifier `structuredThreeProverOuterAccepts` with finite tagged question and
answer alphabets, on the same random tape. Only the gate polynomial depends on the statement. -/
def structuredThreeProverFiniteVerifier
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Stmt → Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) :
    ProverOneRound 3 Stmt (ThreeProverOuterRandomness F m Y)
      (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D)) where
  query := fun i _ randomness =>
    structuredThreeProverFiniteQuestions L basis hhf hm hhh hl lineTag fs randomness i
  decide := fun phi randomness answers =>
    structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
      psi1 (gatePolynomial phi) lineTag fs
      (fun _ => threeProverPointAnswer
        (decodeThreeProverFiniteAnswer (answers 0)))
      (fun _ => threeProverLineAnswer
        (decodeThreeProverFiniteAnswer (answers 1)))
      (fun _ => threeProverSurfaceAnswer
        (decodeThreeProverFiniteAnswer (answers 2)))
      randomness

/-- For every finite strategy profile and every random tape, the finite structured verifier
accepts exactly when `structuredThreeProverOuterAccepts` accepts the three decoded oracles. -/
theorem structuredThreeProverFiniteVerifier_accepts_iff
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Stmt → Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (phi : Stmt)
    (strat : ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D)))
    (randomness : ThreeProverOuterRandomness F m Y) :
    (structuredThreeProverFiniteVerifier L basis hh4 hhf hm hhh hl
        psi1 gatePolynomial lineTag fs).accepts phi strat randomness ↔
      structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
        psi1 (gatePolynomial phi) lineTag fs
        (threeProverPointOracleOfStrategy L strat)
        (threeProverLineOracleOfStrategy L strat)
        (threeProverSurfaceOracleOfStrategy L strat) randomness := by
  rcases randomness with ⟨outer, inner, z, y, v⟩
  cases outer <;> cases inner
  · rfl
  · by_cases hz : z = 0
    · simp [ProverOneRound.accepts, structuredThreeProverFiniteVerifier,
        structuredThreeProverFiniteQuestions, threeProverPointOracleOfStrategy,
        threeProverLineOracleOfStrategy, structuredThreeProverOuterAccepts,
        geometricOriginPolynomial, originPolynomialOfProjectiveOracle,
        originLineQuestionOfDirection, hz]
    · simp [ProverOneRound.accepts, structuredThreeProverFiniteVerifier,
        structuredThreeProverFiniteQuestions, threeProverPointOracleOfStrategy,
        threeProverLineOracleOfStrategy, structuredThreeProverOuterAccepts,
        geometricOriginPolynomial, originPolynomialOfProjectiveOracle,
        originLineQuestionOfDirection, hz]
  · rfl
  · rfl

/-- The acceptance probability of a finite strategy profile for the structured verifier equals
that of its three decoded oracles. -/
theorem structuredThreeProverFiniteVerifier_acceptanceProb_eq
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Stmt → Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (phi : Stmt)
    (strat : ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D))) :
    (structuredThreeProverFiniteVerifier L basis hh4 hhf hm hhh hl
        psi1 gatePolynomial lineTag fs).acceptanceProb phi strat =
      Probability.eventProb (structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
        psi1 (gatePolynomial phi) lineTag fs
        (threeProverPointOracleOfStrategy L strat)
        (threeProverLineOracleOfStrategy L strat)
        (threeProverSurfaceOracleOfStrategy L strat)) := by
  unfold ProverOneRound.acceptanceProb
  congr 1
  funext randomness
  exact propext (structuredThreeProverFiniteVerifier_accepts_iff
    L basis hh4 hhf hm hhh hl psi1 gatePolynomial lineTag fs phi strat randomness)

/-- Encoding three oracles as a finite strategy preserves acceptance by the finite structured
verifier on every random tape. -/
theorem structuredThreeProverFiniteVerifier_encode_accepts_iff
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} {Y : Type*} [Fintype Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Stmt → Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (phi : Stmt)
    (pointOracle : (Fin (m + 1) → F) → F)
    (lineOracle : ThreeProverLineQuestion L → BoundedOriginLinePolynomial F d)
    (surfaceOracle : (Fin m → F) → BoundedStructuredConstraintSurfacePolynomial F D)
    (randomness : ThreeProverOuterRandomness F m Y) :
    (structuredThreeProverFiniteVerifier L basis hh4 hhf hm hhh hl
        psi1 gatePolynomial lineTag fs).accepts phi
        (encodeThreeProverStrategy L pointOracle lineOracle surfaceOracle) randomness ↔
      structuredThreeProverOuterAccepts L basis hh4 hhf hm hhh hl
        psi1 (gatePolynomial phi) lineTag fs pointOracle lineOracle surfaceOracle randomness := by
  rw [structuredThreeProverFiniteVerifier_accepts_iff]
  simp

/-- Perfect completeness of the finite structured verifier: the encoded honest strategies are
accepted with probability `1`. -/
theorem structuredThreeProverFiniteVerifier_honest_acceptanceProb_eq_one
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Stmt → Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (phi : Stmt)
    (P : MvPolynomial (Fin (m + 1)) F) (hP : P.totalDegree ≤ d)
    (hall : ∀ x, structuredConstraintSatisfiedBy basis hh4 hhf hm hhh hl
      psi1 (gatePolynomial phi) fs P x) :
    (structuredThreeProverFiniteVerifier L basis hh4 hhf hm hhh hl
        psi1 gatePolynomial lineTag fs).acceptanceProb phi
      (encodeThreeProverStrategy L (fun z => MvPolynomial.eval z P)
        (honestThreeProverLineOracle L P hP)
        (honestStructuredConstraintSurfaceOracle
          basis hhf hm hhh hl lineTag fs P hP)) = 1 := by
  rw [structuredThreeProverFiniteVerifier_acceptanceProb_eq]
  simp only [threeProverPointOracleOfStrategy_encode,
    threeProverLineOracleOfStrategy_encode, threeProverSurfaceOracleOfStrategy_encode]
  exact structuredThreeProverOuter_honest_acceptanceProb_eq_one L
    basis hh4 hhf hm hhh hl psi1 (gatePolynomial phi) lineTag fs P hP hall

/-- Soundness of the finite structured verifier: the soundness bound of the structured
verifier, applied to the decoded oracles, bounds every finite strategy profile. -/
theorem structuredThreeProverFiniteVerifier_acceptanceProb_le_one_sub_half
    {Stmt F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h l m d D : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {direction : Y → (Fin (m + 1) → F)} (L : LineSystem direction)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Stmt → Fin l → MvPolynomial (Fin m) F)
    (lineTag : StructuredConstraintSurfaceLine l m ↪ F)
    (fs : StructuredConstraintNode l m → F) (phi : Stmt)
    (strat : ProverOneRound.Strategy 3 (ThreeProverFiniteQuestion L)
      (Fin (2 ^ threeProverFiniteAnswerBits F d D)))
    {lambda delta epsilon : ℝ}
    (hL : IsCanonicalLineSystem L) (hdir : ∀ w : Y, direction w ≠ 0)
    (hd : 5 * d ≤ Fintype.card F)
    (hmd : 6 * ((m + 1) * d) ≤ Fintype.card F)
    (hFbig : 2 ^ 100 * (((m + 1 : ℕ) : ℝ) * fieldBitSize F) ≤
      (Fintype.card F : ℝ))
    (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hlam : lambda ≤
      1 / (2 ^ 100 * (((m + 1 : ℕ) : ℝ) * fieldBitSize F)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (m + 1))
    (hdelta : 0 < delta)
    (hgap : ∀ P : MvPolynomial (Fin (m + 1)) F, P.totalDegree ≤ d →
      Probability.eventProb (structuredConstraintSatisfiedBy basis hh4 hhf hm hhh hl
        psi1 (gatePolynomial phi) fs P) ≤ epsilon)
    (hbudget :
      2 ^ 40 * delta +
          (((m + 1) * (structuredConstraintSurfaceLineCount l m - 1) : ℕ) : ℝ) /
            (Fintype.card F : ℝ) + epsilon +
          ((D + d * structuredConstraintSurfaceLineCount l m : ℕ) : ℝ) /
            (Fintype.card F : ℝ) ≤
        1 - delta) :
    (structuredThreeProverFiniteVerifier L basis hh4 hhf hm hhh hl
        psi1 gatePolynomial lineTag fs).acceptanceProb phi strat ≤ 1 - delta / 2 := by
  rw [structuredThreeProverFiniteVerifier_acceptanceProb_eq]
  exact structuredThreeProverOuter_acceptanceProb_le_one_sub_half L
    basis hh4 hhf hm hhh hl psi1 (gatePolynomial phi) lineTag fs
    (threeProverPointOracleOfStrategy L strat)
    (threeProverLineOracleOfStrategy L strat)
    (threeProverSurfaceOracleOfStrategy L strat)
    hL hdir hd hmd hFbig hlambda hbias hlam hcardY hdelta hgap hbudget

/-! ## Theorem 6.1: the uniform circuit and the verifier -/

open PCP.MRLowDegree
open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

/-- Structured constraint satisfaction is invariant under casting along an equality `l = l'` of
layer counts. It identifies the circuit-dependent layer type with the single layer type
determined by the input length. -/
theorem structuredConstraintSatisfiedBy_castLayer
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l l' : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h)
    (e : l = l') (hl : 0 < l) (hl' : 0 < l')
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l' → MvPolynomial (Fin m) F)
    (fs : StructuredConstraintNode l' m → F)
    (P : MvPolynomial (Fin (m + 1)) F) (x : Fin m → F) :
    structuredConstraintSatisfiedBy basis hh4 hhf hm hhh hl'
        psi1 gatePolynomial fs P x ↔
      structuredConstraintSatisfiedBy basis hh4 hhf hm hhh hl psi1
        (fun i ↦ gatePolynomial (Fin.cast e i))
        (fun node ↦ fs (Equiv.cast
          (congrArg (fun k ↦ StructuredConstraintNode k m) e) node)) P x := by
  subst l'
  rfl

/-- The uniformly padded circuit used for a size-`n` formula. -/
def theorem61Circuit {n : ℕ} (phi : SizedThreeSAT n) :=
  blockPaddedTranslatedCircuit (theorem61BlockDimension n)
    (theorem61CircuitValueInput phi).2.1
    (theorem61CircuitValueInput phi).1.2

/-- After uniform padding, every size-`n` circuit has the same number of layers. -/
theorem theorem61LayerCount_eq_routeDimension (n : ℕ) (phi : SizedThreeSAT n) :
    theorem61LayerCount n = 5 * RouteDimension (theorem61Circuit phi) := by
  rw [theorem61LayerCount_eq, theorem61Circuit,
    ← theorem61RouteFactorization n phi]

/-- Canonical field labels for the constant-size gate alphabet. -/
def theorem61GateNodes (n : ℕ) : ConstantGateType → Theorem61Field n :=
  canonicalConstantGateNodesOf (constantGateType_card_le_theorem61Field n)

/-- The fixed gate-rule polynomial used by every size-`n` verifier. -/
def theorem61GateRulePolynomial (n : ℕ) :
    MvPolynomial (Fin 4) (Theorem61Field n) :=
  gateRuleInterpolate (theorem61GateNodes n)
    (fun v : Fin 4 → ZMod 2 ↦
      structuredBinaryBlockEmbedding (theorem61Basis n)
        (theorem61_four_le_fieldBits n) (m := 1) v 0)
    (constantGateRule (F := Theorem61Field n))

/-- The circuit-specific gate table, cast to the common size-`n` layer type. -/
def theorem61GatePolynomial (n : ℕ) (phi : SizedThreeSAT n) :
    Fin (theorem61LayerCount n) →
      MvPolynomial (Fin (theorem61BlockDimension n)) (Theorem61Field n) :=
  fun i ↦
    structuredGateInterpolants
      (theorem61Basis n) (theorem61BlockHeight_le_fieldBits n)
      (theorem61GateNodes n)
      (canonicalConstantGateTableBlocked
        (theorem61Circuit phi) (theorem61RouteFactorization n phi)
        (blockPaddedTranslatedCircuit_routeDimension_ge_five
          (theorem61BlockDimension n)
          (theorem61CircuitValueInput phi).2.1
          (theorem61CircuitValueInput phi).1.2))
      (Fin.cast (theorem61LayerCount_eq_routeDimension n phi) i)

/-- The number of shared random bits: two test-selection coins, `m + 2` field elements, and the
two coordinates of the AGHP seed. -/
def theorem61RandomBits (n : ℕ) : ℕ :=
  2 + (theorem61BlockDimension n + 2) * theorem61FieldBits n +
    2 * theorem61SeedBits n

/-- The structured verifier for size-`n` formulas, before its random tape is reindexed as a bit
string. -/
def theorem61SemanticVerifier (n : ℕ) :
    ProverOneRound 3 (SizedThreeSAT n)
      (ThreeProverOuterRandomness (Theorem61Field n) (theorem61BlockDimension n)
        (GaloisField 2 (theorem61SeedBits n) ×
          GaloisField 2 (theorem61SeedBits n)))
      (ThreeProverFiniteQuestion (theorem61LineSystem n))
      (Fin (2 ^ threeProverFiniteAnswerBits (Theorem61Field n)
        (theorem61Degree n) (theorem61SurfaceDegree n))) :=
  structuredThreeProverFiniteVerifier
    (theorem61LineSystem n) (theorem61Basis n)
    (theorem61_four_le_fieldBits n) (theorem61BlockHeight_le_fieldBits n)
    (theorem61BlockDimension_pos n) (theorem61BlockHeight_pos n)
    (theorem61LayerCount_pos n) (theorem61GateRulePolynomial n)
    (theorem61GatePolynomial n) (theorem61SurfaceLineEmbedding n)
    (theorem61NodeEmbedding n)

/-- The Theorem 6.1 verifier, on exactly `Fin (2 ^ theorem61RandomBits n)` random coins. -/
def theorem61Verifier (n : ℕ) :
    ProverOneRound 3 (SizedThreeSAT n) (Fin (2 ^ theorem61RandomBits n))
      (ThreeProverFiniteQuestion (theorem61LineSystem n))
      (Fin (2 ^ threeProverFiniteAnswerBits (Theorem61Field n)
        (theorem61Degree n) (theorem61SurfaceDegree n))) :=
  (theorem61SemanticVerifier n).reindexRandomness
    (threeProverOuterRandomnessEquivFin
      (Nat.ne_of_gt (theorem61FieldBits_pos n))
      (Nat.ne_of_gt (theorem61SeedBits_pos n))).symm

/-- Perfect completeness of `theorem61SemanticVerifier`. -/
theorem theorem61SemanticCompleteness (n : ℕ) :
    (theorem61SemanticVerifier n).CompletenessAtLeast 1
      sizedThreeSATSatisfiable := by
  intro phi hsat
  let C := theorem61Circuit phi
  have hmh : theorem61BlockDimension n * theorem61BlockHeight n =
      RouteDimension C := theorem61RouteFactorization n phi
  have hNF : OneInputNodePerVar C :=
    blockPaddedTranslatedCircuit_oneInputNodePerVar
      (theorem61BlockDimension n)
      (theorem61CircuitValueInput phi).2.1
      (theorem61CircuitValueInput phi).1.2
  have hN : 5 ≤ RouteDimension C :=
    blockPaddedTranslatedCircuit_routeDimension_ge_five
      (theorem61BlockDimension n)
      (theorem61CircuitValueInput phi).2.1
      (theorem61CircuitValueInput phi).1.2
  have hsatC : C.Satisfiable := by
    apply (blockPaddedTranslatedCircuit_satisfiable_iff
      (theorem61BlockDimension n)
      (theorem61CircuitValueInput phi).2.1
      (theorem61CircuitValueInput phi).1.2).mpr
    exact (theorem61CircuitValueInput_satisfiable_iff phi).mpr hsat
  have hlayer : theorem61LayerCount n = 5 * RouteDimension C :=
    theorem61LayerCount_eq_routeDimension n phi
  let e : StructuredConstraintNode (5 * RouteDimension C)
      (theorem61BlockDimension n) ≃
      StructuredConstraintNode (theorem61LayerCount n)
        (theorem61BlockDimension n) :=
    Equiv.cast (congrArg
      (fun l ↦ StructuredConstraintNode l (theorem61BlockDimension n)) hlayer.symm)
  let fsC : StructuredConstraintNode (5 * RouteDimension C)
      (theorem61BlockDimension n) → Theorem61Field n :=
    fun x ↦ theorem61NodeEmbedding n (e x)
  have hfsC : Function.Injective fsC :=
    (theorem61NodeEmbedding n).injective.comp e.injective
  rcases exists_canonicalStructuredConstraintSatisfiedPolynomial_of_satisfiable
      (theorem61Basis n) (theorem61_four_le_fieldBits n)
      (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
      (theorem61BlockHeight_pos n) C hmh hNF hN
      (constantGateType_card_le_theorem61Field n) hsatC fsC hfsC with
    ⟨P, hPraw, hallraw⟩
  have hdegree := structuredHonestBundledDegree_le_theorem61Degree n
    (theorem61Basis n) (theorem61_four_le_fieldBits n)
    (constantGateType_card_le_theorem61Field n)
  rw [hlayer] at hdegree
  have hP : P.totalDegree ≤ theorem61Degree n := hPraw.trans hdegree
  have hall : ∀ x, structuredConstraintSatisfiedBy
      (theorem61Basis n) (theorem61_four_le_fieldBits n)
      (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
      (theorem61BlockHeight_pos n) (theorem61LayerCount_pos n)
      (theorem61GateRulePolynomial n) (theorem61GatePolynomial n phi)
      (theorem61NodeEmbedding n) P x := by
    intro x
    have hx := (structuredConstraintSatisfiedBy_castLayer
      (theorem61Basis n) (theorem61_four_le_fieldBits n)
      (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
      (theorem61BlockHeight_pos n) hlayer (theorem61LayerCount_pos n)
      (by omega) (theorem61GateRulePolynomial n)
      (structuredGateInterpolants
        (theorem61Basis n) (theorem61BlockHeight_le_fieldBits n)
        (theorem61GateNodes n)
        (canonicalConstantGateTableBlocked C hmh hN))
      fsC P x).mp (hallraw x)
    have hfscast :
        (fun node ↦ fsC (Equiv.cast
          (congrArg (fun k ↦ StructuredConstraintNode k
            (theorem61BlockDimension n)) hlayer) node)) =
          (theorem61NodeEmbedding n : StructuredConstraintNode
            (theorem61LayerCount n) (theorem61BlockDimension n) →
              Theorem61Field n) := by
      funext node
      unfold fsC e
      simp only [Equiv.cast_apply, cast_cast]
      rfl
    rw [hfscast] at hx
    have hgatecast :
        (fun i ↦ structuredGateInterpolants
          (theorem61Basis n) (theorem61BlockHeight_le_fieldBits n)
          (theorem61GateNodes n) (canonicalConstantGateTableBlocked C hmh hN)
          (Fin.cast hlayer i)) = theorem61GatePolynomial n phi := by
      funext i
      unfold theorem61GatePolynomial C theorem61Circuit
      rfl
    rw [hgatecast] at hx
    exact hx
  refine ⟨encodeThreeProverStrategy (theorem61LineSystem n)
    (fun z ↦ MvPolynomial.eval z P)
    (honestThreeProverLineOracle (theorem61LineSystem n) P hP)
    (honestStructuredConstraintSurfaceOracle
      (theorem61Basis n) (theorem61BlockHeight_le_fieldBits n)
      (theorem61BlockDimension_pos n) (theorem61BlockHeight_pos n)
      (theorem61LayerCount_pos n) (theorem61SurfaceLineEmbedding n)
      (theorem61NodeEmbedding n) P hP), ?_⟩
  rw [theorem61SemanticVerifier]
  have hone := structuredThreeProverFiniteVerifier_honest_acceptanceProb_eq_one
    (theorem61LineSystem n) (theorem61Basis n)
    (theorem61_four_le_fieldBits n) (theorem61BlockHeight_le_fieldBits n)
    (theorem61BlockDimension_pos n) (theorem61BlockHeight_pos n)
    (theorem61LayerCount_pos n) (theorem61GateRulePolynomial n)
    (theorem61GatePolynomial n) (theorem61SurfaceLineEmbedding n)
    (theorem61NodeEmbedding n) phi P hP hall
  exact hone.ge

/-- Perfect completeness of `theorem61Verifier`, transported along the random-tape
reindexing. -/
theorem theorem61Completeness (n : ℕ) :
    (theorem61Verifier n).CompletenessAtLeast 1 sizedThreeSATSatisfiable := by
  intro phi hsat
  rcases theorem61SemanticCompleteness n phi hsat with ⟨strat, hstrat⟩
  refine ⟨strat, ?_⟩
  unfold theorem61Verifier theorem61RandomBits Theorem61Field
  rw [ProverOneRound.reindexRandomness_acceptanceProb]
  exact hstrat

set_option maxRecDepth 2048 in
/-- Soundness `1 - theorem61Delta / 2` of `theorem61SemanticVerifier` on unsatisfiable
formulas. -/
theorem theorem61SemanticSoundness (n : ℕ) :
    (theorem61SemanticVerifier n).SoundnessAtMost
      (1 - theorem61Delta / 2) sizedThreeSATSatisfiable := by
  intro phi hno strat
  let C := theorem61Circuit phi
  have hmh : theorem61BlockDimension n * theorem61BlockHeight n =
      RouteDimension C := theorem61RouteFactorization n phi
  have hNF : OneInputNodePerVar C :=
    blockPaddedTranslatedCircuit_oneInputNodePerVar
      (theorem61BlockDimension n)
      (theorem61CircuitValueInput phi).2.1
      (theorem61CircuitValueInput phi).1.2
  have hN : 5 ≤ RouteDimension C :=
    blockPaddedTranslatedCircuit_routeDimension_ge_five
      (theorem61BlockDimension n)
      (theorem61CircuitValueInput phi).2.1
      (theorem61CircuitValueInput phi).1.2
  have hnoC : ¬C.Satisfiable := by
    intro hsatC
    apply hno
    apply (theorem61CircuitValueInput_satisfiable_iff phi).mp
    exact (blockPaddedTranslatedCircuit_satisfiable_iff
      (theorem61BlockDimension n)
      (theorem61CircuitValueInput phi).2.1
      (theorem61CircuitValueInput phi).1.2).mp hsatC
  have hlayer : theorem61LayerCount n = 5 * RouteDimension C :=
    theorem61LayerCount_eq_routeDimension n phi
  let e : StructuredConstraintNode (5 * RouteDimension C)
      (theorem61BlockDimension n) ≃
      StructuredConstraintNode (theorem61LayerCount n)
        (theorem61BlockDimension n) :=
    Equiv.cast (congrArg
      (fun l ↦ StructuredConstraintNode l (theorem61BlockDimension n)) hlayer.symm)
  let fsC : StructuredConstraintNode (5 * RouteDimension C)
      (theorem61BlockDimension n) → Theorem61Field n :=
    fun x ↦ theorem61NodeEmbedding n (e x)
  have hgap : ∀ P : MvPolynomial (Fin (theorem61BlockDimension n + 1))
      (Theorem61Field n), P.totalDegree ≤ theorem61Degree n →
      Probability.eventProb (structuredConstraintSatisfiedBy
        (theorem61Basis n) (theorem61_four_le_fieldBits n)
        (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
        (theorem61BlockHeight_pos n) (theorem61LayerCount_pos n)
        (theorem61GateRulePolynomial n) (theorem61GatePolynomial n phi)
        (theorem61NodeEmbedding n) P) ≤ theorem61ConstraintError n := by
    intro P hP
    have hraw := canonicalStructuredConstraint_eventProb_le_of_not_satisfiable
      (theorem61Basis n) (theorem61_four_le_fieldBits n)
      (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
      (theorem61BlockHeight_pos n) C hmh hNF hN
      (constantGateType_card_le_theorem61Field n) hnoC fsC P
      (theorem61Degree n) hP
    have hfscast :
        (fun node ↦ fsC (Equiv.cast
          (congrArg (fun k ↦ StructuredConstraintNode k
            (theorem61BlockDimension n)) hlayer) node)) =
          (theorem61NodeEmbedding n : StructuredConstraintNode
            (theorem61LayerCount n) (theorem61BlockDimension n) →
              Theorem61Field n) := by
      funext node
      unfold fsC e
      simp only [Equiv.cast_apply, cast_cast]
      rfl
    have hgatecast :
        (fun i ↦ structuredGateInterpolants
          (theorem61Basis n) (theorem61BlockHeight_le_fieldBits n)
          (theorem61GateNodes n) (canonicalConstantGateTableBlocked C hmh hN)
          (Fin.cast hlayer i)) = theorem61GatePolynomial n phi := by
      funext i
      unfold theorem61GatePolynomial C theorem61Circuit
      rfl
    have hiff : ∀ x,
        structuredConstraintSatisfiedBy
            (theorem61Basis n) (theorem61_four_le_fieldBits n)
            (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
            (theorem61BlockHeight_pos n) (by omega)
            (theorem61GateRulePolynomial n)
            (structuredGateInterpolants
              (theorem61Basis n) (theorem61BlockHeight_le_fieldBits n)
              (theorem61GateNodes n)
              (canonicalConstantGateTableBlocked C hmh hN)) fsC P x ↔
          structuredConstraintSatisfiedBy
            (theorem61Basis n) (theorem61_four_le_fieldBits n)
            (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
            (theorem61BlockHeight_pos n) (theorem61LayerCount_pos n)
            (theorem61GateRulePolynomial n) (theorem61GatePolynomial n phi)
            (theorem61NodeEmbedding n) P x := by
      intro x
      have hx := structuredConstraintSatisfiedBy_castLayer
        (theorem61Basis n) (theorem61_four_le_fieldBits n)
        (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
        (theorem61BlockHeight_pos n) hlayer (theorem61LayerCount_pos n)
        (by omega) (theorem61GateRulePolynomial n)
        (structuredGateInterpolants
          (theorem61Basis n) (theorem61BlockHeight_le_fieldBits n)
          (theorem61GateNodes n)
          (canonicalConstantGateTableBlocked C hmh hN)) fsC P x
      rw [hfscast, hgatecast] at hx
      exact hx
    calc
      _ ≤ Probability.eventProb (fun x ↦
          structuredConstraintSatisfiedBy
            (theorem61Basis n) (theorem61_four_le_fieldBits n)
            (theorem61BlockHeight_le_fieldBits n) (theorem61BlockDimension_pos n)
            (theorem61BlockHeight_pos n) (by omega)
            (theorem61GateRulePolynomial n)
            (structuredGateInterpolants
              (theorem61Basis n) (theorem61BlockHeight_le_fieldBits n)
              (theorem61GateNodes n)
              (canonicalConstantGateTableBlocked C hmh hN)) fsC P x) :=
        Probability.eventProb_mono fun x hx ↦ (hiff x).mpr hx
      _ ≤ theorem61ConstraintError n := by
        simpa [theorem61ConstraintError, theorem61GateRulePolynomial,
          theorem61GateNodes] using hraw
  unfold theorem61SemanticVerifier
  exact structuredThreeProverFiniteVerifier_acceptanceProb_le_one_sub_half
    (theorem61LineSystem n) (theorem61Basis n)
    (theorem61_four_le_fieldBits n) (theorem61BlockHeight_le_fieldBits n)
    (theorem61BlockDimension_pos n) (theorem61BlockHeight_pos n)
    (theorem61LayerCount_pos n) (theorem61GateRulePolynomial n)
    (theorem61GatePolynomial n) (theorem61SurfaceLineEmbedding n)
    (theorem61NodeEmbedding n) phi strat
    (theorem61LineSystem_canonical n) (theorem61Direction_ne_zero n)
    (theorem61_five_mul_degree_le_field n)
    (theorem61_six_mul_dimension_degree_le_field n)
    (theorem61_largeField n) (le_of_lt (theorem61Bias_pos n))
    (theorem61Direction_smallBias n) (theorem61Bias_le_required n)
    (theorem61Direction_card_le_field_pow n) theorem61Delta_pos hgap
    (by simpa [theorem61SurfaceLineCount] using theorem61_soundnessBudget n)

/-- Soundness `1 - theorem61Delta / 2` of `theorem61Verifier`, transported along the random-tape
reindexing. -/
theorem theorem61Soundness (n : ℕ) :
    (theorem61Verifier n).SoundnessAtMost
      (1 - theorem61Delta / 2) sizedThreeSATSatisfiable := by
  intro phi hno strat
  have hsound := theorem61SemanticSoundness n phi hno strat
  unfold theorem61Verifier theorem61RandomBits Theorem61Field
  rw [ProverOneRound.reindexRandomness_acceptanceProb]
  exact hsound

/-- A degree-`d` univariate answer is determined by its first `d+1` coefficients. -/
theorem card_boundedOriginLinePolynomial_le
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Fintype.card (BoundedOriginLinePolynomial F d) ≤
      Fintype.card F ^ (d + 1) := by
  have hinjective : Function.Injective
      (fun p : BoundedOriginLinePolynomial F d ↦
        fun i : Fin (d + 1) ↦ p.1.coeff i) := by
    intro p q hpq
    apply Subtype.ext
    apply Polynomial.ext
    intro i
    by_cases hi : i ≤ d
    · exact congrFun hpq ⟨i, by omega⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (p.2.trans_lt (lt_of_not_ge hi)),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (q.2.trans_lt (lt_of_not_ge hi))]
  simpa using Fintype.card_le_of_injective
    (fun p : BoundedOriginLinePolynomial F d ↦
      fun i : Fin (d + 1) ↦ p.1.coeff i) hinjective

/-- A total-degree-`D` bivariate answer injects into the coefficient box of side `D+1`. -/
theorem card_boundedClauseSurfacePolynomial_le
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (D : ℕ) :
    Fintype.card (BoundedClauseSurfacePolynomial F D) ≤
      Fintype.card F ^ ((D + 1) ^ 2) := by
  let e : BoundedClauseSurfacePolynomial F D →
      {p // p ∈ PCP.HarshaSudan.degreeLEPolynomialFinset F 2 D} :=
    fun p ↦ ⟨p.1, (PCP.HarshaSudan.mem_degreeLEPolynomialFinset p.1).2 p.2⟩
  have he : Function.Injective e := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg
      (fun z : {p // p ∈ PCP.HarshaSudan.degreeLEPolynomialFinset F 2 D} ↦ z.1) hpq
  exact (Fintype.card_le_of_injective e he).trans
    (by simpa using PCP.HarshaSudan.degreeLEPolynomialFinset_card_le_pow_box F 2 D)

/-- An explicit upper bound on the bit length of the tagged answer alphabet, from the
coefficient-box counts above. -/
theorem theorem61AnswerBits_le (n : ℕ) :
    threeProverFiniteAnswerBits (Theorem61Field n)
        (theorem61Degree n) (theorem61SurfaceDegree n) ≤
      2 + theorem61FieldBits n * (theorem61SurfaceDegree n + 1) ^ 2 := by
  let q := Fintype.card (Theorem61Field n)
  let d := theorem61Degree n
  let D := theorem61SurfaceDegree n
  let E := (D + 1) ^ 2
  have hq : 2 ≤ q := by
    dsimp [q]
    rw [theorem61Field_card]
    exact Nat.one_lt_two_pow (Nat.ne_of_gt (theorem61FieldBits_pos n))
  have hL : 0 < theorem61SurfaceLineCount n := by
    unfold theorem61SurfaceLineCount structuredConstraintSurfaceLineCount
    omega
  have hdD : d ≤ D := by
    dsimp [d, D, theorem61SurfaceDegree]
    exact Nat.le_mul_of_pos_right _ hL
  have hdE : d + 1 ≤ E := by
    dsimp [E]
    have h : d + 1 ≤ D + 1 := Nat.succ_le_succ hdD
    apply h.trans
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hqE : q ≤ q ^ E := by
    have hE : 1 ≤ E := by
      dsimp [E]
      nlinarith
    simpa using (Nat.pow_le_pow_iff_right hq).2 hE
  have hline : Fintype.card (BoundedOriginLinePolynomial (Theorem61Field n) d) ≤
      q ^ E := by
    exact (card_boundedOriginLinePolynomial_le (Theorem61Field n) d).trans
      ((Nat.pow_le_pow_iff_right hq).2 hdE)
  have hsurface :
      Fintype.card (BoundedClauseSurfacePolynomial (Theorem61Field n) D) ≤ q ^ E := by
    simpa [q, D, E] using
      card_boundedClauseSurfacePolynomial_le (Theorem61Field n) D
  unfold threeProverFiniteAnswerBits
  apply Nat.clog_le_of_le_pow
  have hcard : Fintype.card
      (ThreeProverFiniteAnswer (Theorem61Field n) d D) ≤ 4 * q ^ E := by
    simp only [ThreeProverFiniteAnswer, Fintype.card_sum]
    have : q + Fintype.card (BoundedOriginLinePolynomial (Theorem61Field n) d) +
        Fintype.card (BoundedClauseSurfacePolynomial (Theorem61Field n) D) ≤
          q ^ E + q ^ E + q ^ E := by omega
    omega
  calc
    Fintype.card (ThreeProverFiniteAnswer (Theorem61Field n) d D) ≤
        4 * q ^ E := hcard
    _ = 2 ^ (2 + theorem61FieldBits n * E) := by
      rw [show q = 2 ^ theorem61FieldBits n by
        dsimp [q]
        exact theorem61Field_card n]
      calc
        4 * (2 ^ theorem61FieldBits n) ^ E =
            2 ^ 2 * 2 ^ (theorem61FieldBits n * E) := by rw [pow_mul]; norm_num
        _ = 2 ^ (2 + theorem61FieldBits n * E) := by rw [pow_add]
    _ = 2 ^ (2 + theorem61FieldBits n *
        (theorem61SurfaceDegree n + 1) ^ 2) := by rfl

/-- The binary ceiling logarithm differs from the real binary logarithm by at most one. -/
theorem cast_clog_two_le_logb_add_one_bsvw (x : ℕ) (hx : 1 ≤ x) :
    (Nat.clog 2 x : ℝ) ≤ Real.logb 2 x + 1 := by
  rw [← Real.natCeil_logb_natCast]
  exact (Nat.ceil_lt_add_one
    (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hx))).le

set_option maxHeartbeats 1000000 in
/-- The random-bit count is `log n + O(√log n · log log n)`: there is `C > 0` with
`theorem61RandomBits n ≤ log n + C √log n · log (log n + 2)` for all `n ≥ 2`. -/
theorem theorem61RandomBits_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (theorem61RandomBits n : ℝ) ≤
        PCP.logInputSize n +
          C * sqrtLog n * Real.log (PCP.logInputSize n + 2) := by
  refine ⟨120000, by norm_num, ?_⟩
  intro n hn
  let L : ℝ := PCP.logInputSize n
  let s : ℝ := sqrtLog n
  let t : ℝ := Real.log (L + 2)
  let m : ℕ := theorem61BlockDimension n
  let h : ℕ := theorem61BlockHeight n
  let x : ℕ := theorem61MarginBase n
  let e : ℕ := theorem61FieldOverhead n
  let f : ℕ := theorem61FieldBits n
  let B : ℕ := (m + 1) * f
  let u : ℕ := uniformRouteDimension (theorem61ThreeSATGateCount n)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have htwo := Real.log_two_gt_d9
    norm_num at htwo ⊢
    linarith
  have hLone : 1 ≤ L := by
    have hlogmono : Real.log 2 ≤ Real.log (n : ℝ) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    dsimp [L]
    simp only [PCP.logInputSize, Nat.max_eq_left hn]
    exact (le_div_iff₀ hlog2pos).2 (by simpa using hlogmono)
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hLone
  have hLnonneg : 0 ≤ L := hLpos.le
  have hsSq : s ^ 2 = L := by
    dsimp [s, sqrtLog]
    exact Real.sq_sqrt hLnonneg
  have hsOne : 1 ≤ s := by
    rw [← Real.sqrt_one, show s = Real.sqrt L by rfl]
    exact Real.sqrt_le_sqrt hLone
  have hsPos : 0 < s := lt_of_lt_of_le (by norm_num) hsOne
  have htOne : 1 ≤ t := by
    have hexp : Real.exp 1 ≤ L + 2 := by
      exact (Real.exp_one_lt_three.le).trans (by linarith)
    dsimp [t]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp
  have htPos : 0 < t := lt_of_lt_of_le (by norm_num) htOne
  have ht_le : t ≤ 2 * s := by
    have harg : L + 2 ≤ 3 * s ^ 2 := by rw [hsSq]; nlinarith
    have hlogarg : Real.log (L + 2) ≤ Real.log (3 * s ^ 2) :=
      Real.log_le_log (by linarith) harg
    have hlog3 : Real.log 3 ≤ 2 := by
      exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans_eq (by norm_num)
    have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hsPos
    calc
      t ≤ Real.log (3 * s ^ 2) := by simpa [t] using hlogarg
      _ = Real.log 3 + 2 * Real.log s := by
        rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 hsPos.ne'),
          Real.log_pow]
        norm_num
      _ ≤ 2 + 2 * (s - 1) := by linarith
      _ = 2 * s := by ring
  have hmEq : m = Nat.ceil s := by
    have hceilPos : 1 ≤ Nat.ceil s := by
      have : 0 < Nat.ceil s := Nat.ceil_pos.mpr hsPos
      omega
    dsimp [m, theorem61BlockDimension]
    exact max_eq_right hceilPos
  have hmLower : s ≤ (m : ℝ) := by
    rw [hmEq]
    exact Nat.le_ceil s
  have hmUpper : (m : ℝ) ≤ 2 * s := by
    rw [hmEq]
    have hceil := Nat.ceil_lt_add_one hsPos.le
    linarith
  have hmPos : 0 < (m : ℝ) := lt_of_lt_of_le hsPos hmLower
  have huNat : u ≤ Nat.clog 2 n + 9 := by
    dsimp [u, uniformRouteDimension]
    apply Nat.clog_le_of_le_pow
    calc
      5 * (3 * theorem61ThreeSATGateCount n + 19) ≤ 512 * n := by
        unfold theorem61ThreeSATGateCount
        omega
      _ ≤ 512 * 2 ^ Nat.clog 2 n :=
        Nat.mul_le_mul_left 512 (Nat.le_pow_clog (by norm_num) n)
      _ = 2 ^ (Nat.clog 2 n + 9) := by rw [pow_add]; norm_num; ring
  have hclogN : (Nat.clog 2 n : ℝ) ≤ L + 1 := by
    have hclog := cast_clog_two_le_logb_add_one_bsvw n (by omega)
    simpa [L, PCP.logInputSize, Nat.max_eq_left hn, Real.logb] using hclog
  have huReal : (u : ℝ) ≤ L + 10 := by
    have : (u : ℝ) ≤ (Nat.clog 2 n + 9 : ℕ) := by exact_mod_cast huNat
    push_cast at this
    linarith
  have hrouteNat : m * h < u + m := by
    change theorem61BlockDimension n * theorem61BlockHeight n <
      uniformRouteDimension (theorem61ThreeSATGateCount n) + theorem61BlockDimension n
    simpa [theorem61BlockHeight, blockedRouteDimension] using
      blockedRouteDimension_lt (theorem61BlockDimension_pos n) (theorem61ThreeSATGateCount n)
  have hrouteReal : (m : ℝ) * (h : ℝ) < (u : ℝ) + m := by
    exact_mod_cast hrouteNat
  have hrouteUpper : (u : ℝ) + m ≤ 14 * s * m := by
    have hleft : (u : ℝ) + m ≤ s ^ 2 + 10 + 2 * s := by
      rw [hsSq]
      linarith
    calc
      (u : ℝ) + m ≤ s ^ 2 + 10 + 2 * s := hleft
      _ ≤ 14 * s ^ 2 := by nlinarith only [hsOne]
      _ ≤ 14 * s * m := by
        calc
          14 * s ^ 2 = (14 * s) * s := by ring
          _ ≤ (14 * s) * m :=
            mul_le_mul_of_nonneg_left hmLower (by positivity)
          _ = 14 * s * m := by ring
  have hhUpper : (h : ℝ) ≤ 14 * s := by
    nlinarith only [hrouteReal, hrouteUpper, hmPos]
  have hmSucc : (m : ℝ) + 1 ≤ 3 * s := by linarith
  have hhSucc : (h : ℝ) + 1 ≤ 15 * s := by linarith
  have hxEq : (x : ℝ) = ((m : ℝ) + 1) * ((h : ℝ) + 1) := by
    dsimp [x, m, h, theorem61MarginBase]
    push_cast
    ring
  have hxReal : (x : ℝ) ≤ 45 * L := by
    rw [hxEq]
    have hprod := mul_le_mul hmSucc hhSucc (by positivity) (by positivity)
    calc
      ((m : ℝ) + 1) * ((h : ℝ) + 1) ≤ (3 * s) * (15 * s) := hprod
      _ = 45 * s ^ 2 := by ring
      _ = 45 * L := by rw [hsSq]
  have hxPos : 0 < (x : ℝ) := by
    exact_mod_cast theorem61MarginBase_pos n
  have hlogx : Real.log (x : ℝ) ≤ 44 + t := by
    have hxLarge : (x : ℝ) ≤ 45 * (L + 2) := by
      calc
        (x : ℝ) ≤ 45 * L := hxReal
        _ ≤ 45 * (L + 2) := by linarith only
    have hmono := Real.log_le_log hxPos hxLarge
    have hlog45 : Real.log 45 ≤ 44 := by
      convert Real.log_le_sub_one_of_pos (show (0 : ℝ) < 45 by norm_num) using 1 <;>
        norm_num
    calc
      Real.log (x : ℝ) ≤ Real.log (45 * (L + 2)) := hmono
      _ = Real.log 45 + t := by
        rw [Real.log_mul (by norm_num : (45 : ℝ) ≠ 0)
          (ne_of_gt (by linarith only [hLpos]) : L + 2 ≠ 0)]
      _ ≤ 44 + t := by linarith only [hlog45]
  have hlogbx : Real.logb 2 (x : ℝ) ≤ 88 + 2 * t := by
    rw [Real.logb]
    apply (div_le_iff₀ hlog2pos).2
    nlinarith only [hlogx, hlog2lower, htOne]
  have hclogX : (Nat.clog 2 x : ℝ) ≤ 91 * t := by
    have hxOne : 1 ≤ x := by
      have hxNat : 0 < x := by
        simpa [x] using theorem61MarginBase_pos n
      omega
    have hc := cast_clog_two_le_logb_add_one_bsvw x hxOne
    exact hc.trans (by nlinarith only [hlogbx, htOne])
  have heUpper : (e : ℝ) ≤ 2120 * t := by
    dsimp [e, theorem61FieldOverhead]
    push_cast
    nlinarith only [hclogX, htOne]
  have hfUpper : (f : ℝ) ≤ 14 * s + 2120 * t := by
    dsimp [f, theorem61FieldBits]
    push_cast
    linarith only [hhUpper, heUpper]
  have hfS : (f : ℝ) ≤ 4254 * s := by
    nlinarith only [hfUpper, ht_le]
  have hBEq : (B : ℝ) = ((m : ℝ) + 1) * (f : ℝ) := by
    dsimp [B]
    push_cast
    rfl
  have hBReal : (B : ℝ) ≤ 12762 * L := by
    rw [hBEq]
    have hprod := mul_le_mul hmSucc hfS (by positivity) (by positivity)
    calc
      ((m : ℝ) + 1) * (f : ℝ) ≤ (3 * s) * (4254 * s) := hprod
      _ = 12762 * s ^ 2 := by ring
      _ = 12762 * L := by rw [hsSq]
  have hBPos : 0 < (B : ℝ) := by
    have hBNat : 0 < B := by
      dsimp [B]
      exact Nat.mul_pos (by omega) (theorem61FieldBits_pos n)
    exact_mod_cast hBNat
  have hlogB : Real.log (B : ℝ) ≤ 12761 + t := by
    have hBLarge : (B : ℝ) ≤ 12762 * (L + 2) := by
      calc
        (B : ℝ) ≤ 12762 * L := hBReal
        _ ≤ 12762 * (L + 2) := by linarith only
    have hmono := Real.log_le_log hBPos hBLarge
    have hlogConst : Real.log 12762 ≤ 12761 := by
      convert Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12762 by norm_num) using 1 <;>
        norm_num
    calc
      Real.log (B : ℝ) ≤ Real.log (12762 * (L + 2)) := hmono
      _ = Real.log 12762 + t := by
        rw [Real.log_mul (by norm_num : (12762 : ℝ) ≠ 0)
          (ne_of_gt (by linarith only [hLpos]) : L + 2 ≠ 0)]
      _ ≤ 12761 + t := by linarith only [hlogConst]
  have hlogbB : Real.logb 2 (B : ℝ) ≤ 25522 + 2 * t := by
    rw [Real.logb]
    apply (div_le_iff₀ hlog2pos).2
    nlinarith only [hlogB, hlog2lower, htOne]
  have hclogB : (Nat.clog 2 B : ℝ) ≤ 25525 * t := by
    have hBOne : 1 ≤ B := by
      have hBNat : 0 < B := by
        dsimp [B]
        exact Nat.mul_pos (by omega) (theorem61FieldBits_pos n)
      omega
    have hc := cast_clog_two_le_logb_add_one_bsvw B hBOne
    exact hc.trans (by nlinarith only [hlogbB, htOne])
  have hseedNat := theorem61_two_mul_seedBits_le n
  have hseed : (2 * theorem61SeedBits n : ℕ) ≤ (204 : ℝ) + 4 * Nat.clog 2 B := by
    exact_mod_cast hseedNat
  push_cast at hseed
  have hseedUpper : 2 * (theorem61SeedBits n : ℝ) ≤ (102304 : ℝ) * t := by
    nlinarith only [hseed, hclogB, htOne]
  have hmTwo : (m : ℝ) + 2 ≤ 4 * s := by
    linarith only [hmUpper, hsOne]
  have hme : ((m : ℝ) + 2) * e ≤ 8480 * s * t := by
    have hmul := mul_le_mul hmTwo heUpper (by positivity) (by positivity)
    calc
      ((m : ℝ) + 2) * e ≤ (4 * s) * (2120 * t) := hmul
      _ = 8480 * s * t := by ring
  have hroute : (m : ℝ) * h ≤ L + 10 + 2 * s := by
    calc
      (m : ℝ) * h ≤ (u : ℝ) + m := hrouteReal.le
      _ ≤ (L + 10) + 2 * s := add_le_add huReal hmUpper
      _ = L + 10 + 2 * s := rfl
  have hs_le_st : s ≤ s * t := by
    simpa using mul_le_mul_of_nonneg_left htOne hsPos.le
  have ht_le_st : t ≤ s * t := by
    simpa using mul_le_mul_of_nonneg_right hsOne htPos.le
  have hone_le_st : 1 ≤ s * t := hsOne.trans hs_le_st
  change ((2 + (m + 2) * f + 2 * theorem61SeedBits n : ℕ) : ℝ) ≤
    L + 120000 * s * t
  push_cast
  have hsplit : ((m : ℝ) + 2) * f =
      (m : ℝ) * h + 2 * h + ((m : ℝ) + 2) * e := by
    dsimp [f, theorem61FieldBits]
    push_cast
    ring
  rw [hsplit]
  nlinarith only [hseedUpper, hme, hroute, hhUpper, hs_le_st, ht_le_st, hone_le_st]

/-- The three answer alphabets fit in one explicit binary coefficient-box exponent. -/
theorem theorem61AnswerBits_le_two_pow (n : ℕ) :
    threeProverFiniteAnswerBits (Theorem61Field n)
        (theorem61Degree n) (theorem61SurfaceDegree n) ≤
      2 ^ (327 + 3 * theorem61BlockHeight n +
        28 * Nat.clog 2 (theorem61MarginBase n)) := by
  let A := threeProverFiniteAnswerBits (Theorem61Field n)
    (theorem61Degree n) (theorem61SurfaceDegree n)
  let f := theorem61FieldBits n
  let D := theorem61SurfaceDegree n
  let h := theorem61BlockHeight n
  let x := theorem61MarginBase n
  let cx := Nat.clog 2 x
  let q := 12 + 4 * cx + h
  let r := f + 2 * (q + 1)
  have hanswer : A ≤ 2 + f * (D + 1) ^ 2 := by
    simpa [A, f, D] using theorem61AnswerBits_le n
  have hxPow : x ≤ 2 ^ cx := by
    dsimp [cx]
    exact Nat.le_pow_clog (by norm_num) x
  have hDpow : D ≤ 2 ^ q := by
    calc
      D ≤ 2272 * x ^ 4 * 2 ^ h := by
        simpa [D, x, h] using theorem61SurfaceDegree_le_marginBase n
      _ ≤ 2 ^ 12 * (2 ^ cx) ^ 4 * 2 ^ h := by
        gcongr
        norm_num
      _ = 2 ^ q := by
        simp [q, pow_add, ← pow_mul, Nat.mul_comm]
  have hDsucc : D + 1 ≤ 2 ^ (q + 1) := by
    calc
      D + 1 ≤ 2 ^ q + 1 := Nat.add_le_add_right hDpow 1
      _ ≤ 2 ^ q + 2 ^ q := Nat.add_le_add_left Nat.one_le_two_pow _
      _ = 2 ^ (q + 1) := by rw [pow_succ]; ring
  have hfPow : f ≤ 2 ^ f := (show f < 2 ^ f from Nat.lt_two_pow_self).le
  have hproduct : f * (D + 1) ^ 2 ≤ 2 ^ r := by
    calc
      f * (D + 1) ^ 2 ≤ 2 ^ f * (2 ^ (q + 1)) ^ 2 :=
        Nat.mul_le_mul hfPow (Nat.pow_le_pow_left hDsucc 2)
      _ = 2 ^ r := by
        rw [← pow_mul, ← pow_add]
        congr 1
        dsimp [r]
        omega
  have hrPos : 0 < r := by
    dsimp [r, f]
    have := theorem61FieldBits_pos n
    omega
  have htwo : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc
    A ≤ 2 + f * (D + 1) ^ 2 := hanswer
    _ ≤ 2 ^ r + 2 ^ r := Nat.add_le_add htwo hproduct
    _ = 2 ^ (r + 1) := by rw [pow_succ]; ring
    _ = 2 ^ (327 + 3 * h + 28 * cx) := by
      congr 1
      dsimp [r, q, f, cx, h, x]
      unfold theorem61FieldBits theorem61FieldOverhead
      omega

set_option maxHeartbeats 1000000 in
/-- The natural coefficient-box exponent is linear in `sqrtLog n`, uniformly for all inputs. -/
theorem theorem61AnswerExponent_le (n : ℕ) :
    (((327 + 3 * theorem61BlockHeight n +
        28 * Nat.clog 2 (theorem61MarginBase n) : ℕ) : ℝ)) ≤
      5465 * sqrtLog n := by
  let N : ℕ := max n 2
  let L : ℝ := PCP.logInputSize n
  let s : ℝ := sqrtLog n
  let t : ℝ := Real.log (L + 2)
  let m : ℕ := theorem61BlockDimension n
  let h : ℕ := theorem61BlockHeight n
  let x : ℕ := theorem61MarginBase n
  let u : ℕ := uniformRouteDimension (theorem61ThreeSATGateCount n)
  have hN : 2 ≤ N := by
    dsimp [N]
    exact le_max_right _ _
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have htwo := Real.log_two_gt_d9
    norm_num at htwo ⊢
    linarith
  have hLone : 1 ≤ L := by
    have hlogmono : Real.log 2 ≤ Real.log (((max n 2 : ℕ) : ℝ)) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast (le_max_right n 2))
    dsimp [L, PCP.logInputSize]
    exact (le_div_iff₀ hlog2pos).2 (by simpa using hlogmono)
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hLone
  have hLnonneg : 0 ≤ L := hLpos.le
  have hsSq : s ^ 2 = L := by
    dsimp [s, sqrtLog]
    exact Real.sq_sqrt hLnonneg
  have hsOne : 1 ≤ s := by
    rw [← Real.sqrt_one, show s = Real.sqrt L by rfl]
    exact Real.sqrt_le_sqrt hLone
  have hsPos : 0 < s := lt_of_lt_of_le (by norm_num) hsOne
  have htOne : 1 ≤ t := by
    have hexp : Real.exp 1 ≤ L + 2 := by
      exact (Real.exp_one_lt_three.le).trans (by linarith)
    dsimp [t]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp
  have ht_le : t ≤ 2 * s := by
    have harg : L + 2 ≤ 3 * s ^ 2 := by rw [hsSq]; nlinarith
    have hlogarg : Real.log (L + 2) ≤ Real.log (3 * s ^ 2) :=
      Real.log_le_log (by linarith) harg
    have hlog3 : Real.log 3 ≤ 2 := by
      convert Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num) using 1 <;>
        norm_num
    have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hsPos
    calc
      t ≤ Real.log (3 * s ^ 2) := by simpa [t] using hlogarg
      _ = Real.log 3 + 2 * Real.log s := by
        rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 hsPos.ne'),
          Real.log_pow]
        norm_num
      _ ≤ 2 + 2 * (s - 1) := by linarith
      _ = 2 * s := by ring
  have hmEq : m = Nat.ceil s := by
    have hceilPos : 1 ≤ Nat.ceil s := by
      have : 0 < Nat.ceil s := Nat.ceil_pos.mpr hsPos
      omega
    dsimp [m, theorem61BlockDimension]
    exact max_eq_right hceilPos
  have hmLower : s ≤ (m : ℝ) := by
    rw [hmEq]
    exact Nat.le_ceil s
  have hmUpper : (m : ℝ) ≤ 2 * s := by
    rw [hmEq]
    have hceil := Nat.ceil_lt_add_one hsPos.le
    linarith
  have hmPos : 0 < (m : ℝ) := lt_of_lt_of_le hsPos hmLower
  have huNat : u ≤ Nat.clog 2 N + 9 := by
    dsimp [u, uniformRouteDimension]
    apply Nat.clog_le_of_le_pow
    calc
      5 * (3 * theorem61ThreeSATGateCount n + 19) ≤ 512 * N := by
        unfold theorem61ThreeSATGateCount
        omega
      _ ≤ 512 * 2 ^ Nat.clog 2 N :=
        Nat.mul_le_mul_left 512 (Nat.le_pow_clog (by norm_num) N)
      _ = 2 ^ (Nat.clog 2 N + 9) := by rw [pow_add]; norm_num; ring
  have hclogN : (Nat.clog 2 N : ℝ) ≤ L + 1 := by
    have hclog := cast_clog_two_le_logb_add_one_bsvw N (by omega)
    simpa [L, N, PCP.logInputSize, Real.logb] using hclog
  have huReal : (u : ℝ) ≤ L + 10 := by
    have huCast : (u : ℝ) ≤ (Nat.clog 2 N + 9 : ℕ) := by exact_mod_cast huNat
    push_cast at huCast
    linarith
  have hrouteNat : m * h < u + m := by
    change theorem61BlockDimension n * theorem61BlockHeight n <
      uniformRouteDimension (theorem61ThreeSATGateCount n) + theorem61BlockDimension n
    simpa [theorem61BlockHeight, blockedRouteDimension] using
      blockedRouteDimension_lt (theorem61BlockDimension_pos n) (theorem61ThreeSATGateCount n)
  have hrouteReal : (m : ℝ) * (h : ℝ) < (u : ℝ) + m := by
    exact_mod_cast hrouteNat
  have hrouteUpper : (u : ℝ) + m ≤ 14 * s * m := by
    have hleft : (u : ℝ) + m ≤ s ^ 2 + 10 + 2 * s := by
      rw [hsSq]
      linarith
    calc
      (u : ℝ) + m ≤ s ^ 2 + 10 + 2 * s := hleft
      _ ≤ 14 * s ^ 2 := by nlinarith only [hsOne]
      _ ≤ 14 * s * m := by
        calc
          14 * s ^ 2 = (14 * s) * s := by ring
          _ ≤ (14 * s) * m := mul_le_mul_of_nonneg_left hmLower (by positivity)
          _ = 14 * s * m := by ring
  have hhUpper : (h : ℝ) ≤ 14 * s := by
    nlinarith only [hrouteReal, hrouteUpper, hmPos]
  have hmSucc : (m : ℝ) + 1 ≤ 3 * s := by linarith
  have hhSucc : (h : ℝ) + 1 ≤ 15 * s := by linarith
  have hxEq : (x : ℝ) = ((m : ℝ) + 1) * ((h : ℝ) + 1) := by
    dsimp [x, m, h, theorem61MarginBase]
    push_cast
    ring
  have hxReal : (x : ℝ) ≤ 45 * L := by
    rw [hxEq]
    have hprod := mul_le_mul hmSucc hhSucc (by positivity) (by positivity)
    calc
      ((m : ℝ) + 1) * ((h : ℝ) + 1) ≤ (3 * s) * (15 * s) := hprod
      _ = 45 * s ^ 2 := by ring
      _ = 45 * L := by rw [hsSq]
  have hxPos : 0 < (x : ℝ) := by
    exact_mod_cast theorem61MarginBase_pos n
  have hlogx : Real.log (x : ℝ) ≤ 44 + t := by
    have hxLarge : (x : ℝ) ≤ 45 * (L + 2) := by
      calc
        (x : ℝ) ≤ 45 * L := hxReal
        _ ≤ 45 * (L + 2) := by linarith only
    have hmono := Real.log_le_log hxPos hxLarge
    have hlog45 : Real.log 45 ≤ 44 := by
      convert Real.log_le_sub_one_of_pos (show (0 : ℝ) < 45 by norm_num) using 1 <;>
        norm_num
    calc
      Real.log (x : ℝ) ≤ Real.log (45 * (L + 2)) := hmono
      _ = Real.log 45 + t := by
        rw [Real.log_mul (by norm_num : (45 : ℝ) ≠ 0)
          (ne_of_gt (by linarith only [hLpos]) : L + 2 ≠ 0)]
      _ ≤ 44 + t := by linarith only [hlog45]
  have hlogbx : Real.logb 2 (x : ℝ) ≤ 88 + 2 * t := by
    rw [Real.logb]
    apply (div_le_iff₀ hlog2pos).2
    nlinarith only [hlogx, hlog2lower, htOne]
  have hclogX : (Nat.clog 2 x : ℝ) ≤ 91 * t := by
    have hxOne : 1 ≤ x := by
      have hxNat : 0 < x := by
        simpa [x] using theorem61MarginBase_pos n
      omega
    have hc := cast_clog_two_le_logb_add_one_bsvw x hxOne
    exact hc.trans (by nlinarith only [hlogbx, htOne])
  change (((327 + 3 * h + 28 * Nat.clog 2 x : ℕ) : ℝ)) ≤ 5465 * s
  push_cast
  nlinarith only [hhUpper, hclogX, ht_le, hsOne]

/-- The answer alphabet has the `2^{O(√log n)}` bit length of Theorem 6.1: there is `C > 0`
with `threeProverFiniteAnswerBits ≤ 2^{C √log n}` for all `n`. -/
theorem theorem61AnswerBits_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (threeProverFiniteAnswerBits (Theorem61Field n)
          (theorem61Degree n) (theorem61SurfaceDegree n) : ℝ) ≤
        Real.rpow 2 (C * sqrtLog n) := by
  refine ⟨5465, by norm_num, ?_⟩
  intro n
  let E := 327 + 3 * theorem61BlockHeight n +
    28 * Nat.clog 2 (theorem61MarginBase n)
  have hnatural := theorem61AnswerBits_le_two_pow n
  have hcast :
      (threeProverFiniteAnswerBits (Theorem61Field n)
          (theorem61Degree n) (theorem61SurfaceDegree n) : ℝ) ≤
        ((2 ^ E : ℕ) : ℝ) := by
    exact_mod_cast hnatural
  have hE : (E : ℝ) ≤ 5465 * sqrtLog n := by
    simpa [E] using theorem61AnswerExponent_le n
  calc
    (threeProverFiniteAnswerBits (Theorem61Field n)
        (theorem61Degree n) (theorem61SurfaceDegree n) : ℝ) ≤
        ((2 ^ E : ℕ) : ℝ) := hcast
    _ = (2 : ℝ) ^ E := by norm_num
    _ = Real.rpow 2 (E : ℝ) := (Real.rpow_natCast 2 E).symm
    _ ≤ Real.rpow 2 (5465 * sqrtLog n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hE

/--
**Theorem 6.1 (Randomness-efficient MIPs)** of BSVW03.

> There exists `γ > 0` and functions `r(n) = log n + O(√log n · log log n)` and
> `a(n) = 2^{O(√log n)}` such that `SAT` is contained in `MIP_{1,1-γ}[3,r,a]`.

The family uses `theorem61Verifier` with `γ = theorem61Delta / 2`; completeness and soundness are
`theorem61Completeness` and `theorem61Soundness`, and the resource bounds are
`theorem61RandomBits_bound` and `theorem61AnswerBits_bound`.
-/
theorem theorem6_1 : Nonempty MIPFamily := by
  refine ⟨{
    gamma := theorem61Delta / 2
    gamma_pos := div_pos theorem61Delta_pos (by norm_num)
    gamma_le_one := by nlinarith [theorem61Delta_le_one]
    randomBits := theorem61RandomBits
    answerBits := fun n ↦ threeProverFiniteAnswerBits (Theorem61Field n)
      (theorem61Degree n) (theorem61SurfaceDegree n)
    Question := fun n ↦ ThreeProverFiniteQuestion (theorem61LineSystem n)
    verifier := theorem61Verifier
    completeness := theorem61Completeness
    soundness := theorem61Soundness
    randomBits_bound := theorem61RandomBits_bound
    answerBits_bound := theorem61AnswerBits_bound
  }⟩

/-- A short-PCP family for `SAT` with binary alphabet, matching Theorem 6.2's
`PCP_{1,β}[r,q]` membership: perfect completeness, a fixed soundness `β < 1`,
randomness `r(n)`, and a fixed query complexity `q`. -/
structure ShortPCPFamily where
  /-- The soundness bound `β` (fixed, independent of `n`). -/
  beta : ℝ
  beta_nonneg : 0 ≤ beta
  beta_lt_one : beta < 1
  /-- The (fixed, `n`-independent) query complexity `q`. -/
  q : ℕ
  q_pos : 0 < q
  /-- Randomness `r(n)`: the verifier for size `n` reads `randomBits n` coins (its random type
  is `Fin (2 ^ randomBits n)`). -/
  randomBits : ℕ → ℕ
  proofSize : ℕ → ℕ
  verifier : ∀ n : ℕ,
    QueryPCPVerifier (SizedThreeSAT n) (proofSize n) 1 q (Fin (2 ^ randomBits n))
  validProof_iff : ∀ (n : ℕ) (φ : SizedThreeSAT n),
    (verifier n).HasValidProof φ ↔ sizedThreeSATSatisfiable φ
  completeness : ∀ n : ℕ, (verifier n).CompletenessOne
  soundness : ∀ n : ℕ, (verifier n).Soundness beta
  /-- "the proof oracles have size `2^{r(n)}`" (BSVW03, Theorem 6.2). -/
  proofSize_eq_pow_randomBits : ∀ n : ℕ, proofSize n = 2 ^ randomBits n
  randomBits_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (randomBits n : ℝ) ≤
      PCP.logInputSize n + C * sqrtLog n * Real.log (PCP.logInputSize n + 2)
  proofSize_bound : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ n : ℕ, 2 ≤ n →
    (proofSize n : ℝ) ≤
      (n : ℝ) * Real.rpow 2 (C * sqrtLog n * (Real.log (sqrtLog n + 2)) ^ c)

/-! ## Binary answer expansion and fixed-query padding -/

/-- The canonical identification of an `answerBits`-bit vector with one proof
symbol in `Fin (2 ^ answerBits)`. -/
def symbolBitsEquiv (answerBits : ℕ) :
    (Fin answerBits → Fin (2 ^ 1)) ≃ Fin (2 ^ answerBits) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Expand every alphabet-valued proof symbol into its binary coordinates. -/
def expandProofSymbols {proofSize answerBits : ℕ}
    (π : QueryProof proofSize answerBits) :
    QueryProof (proofSize * answerBits) 1 :=
  fun k =>
    let ib : Fin proofSize × Fin answerBits := finProdFinEquiv.symm k
    (symbolBitsEquiv answerBits).symm (π ib.1) ib.2

/-- Regroup a binary proof into alphabet-valued proof symbols. -/
def collapseProofBits {proofSize answerBits : ℕ}
    (π : QueryProof (proofSize * answerBits) 1) :
    QueryProof proofSize answerBits :=
  fun i =>
    symbolBitsEquiv answerBits
      (fun b => π (finProdFinEquiv (i, b)))

/-- Replace every alphabet query by one query for each bit of its answer. -/
def bitExpand {Stmt Rand : Type*} [Fintype Rand]
    {proofSize answerBits queryCount : ℕ}
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand) :
    QueryPCPVerifier Stmt (proofSize * answerBits) 1
      (queryCount * answerBits) Rand where
  query := fun φ R k =>
    let jb : Fin queryCount × Fin answerBits := finProdFinEquiv.symm k
    finProdFinEquiv (V.query φ R jb.1, jb.2)
  acceptLocal := fun φ R answers =>
    V.acceptLocal φ R (fun j =>
      symbolBitsEquiv answerBits
        (fun b => answers (finProdFinEquiv (j, b))))
  validProof := fun φ π => V.validProof φ (collapseProofBits π)

/-- Binary answer expansion followed by padding to a fixed number of queries `queryCount'`. -/
def bitExpandPadQuery {Stmt Rand : Type*} [Fintype Rand]
    {proofSize answerBits queryCount queryCount' : ℕ}
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (hquery : queryCount * answerBits ≤ queryCount') :
    QueryPCPVerifier Stmt (proofSize * answerBits + 1) 1 queryCount' Rand :=
  (bitExpand V).padQueryCount hquery

/-- Binary answer expansion and fixed-query padding preserve the verifier's
valid-proof predicate, perfect completeness, and soundness. This is the first
normalization applied to the family of `PCP.MRTwoQuery.theorem6_main` in the proof of BSVW03
Theorem 6.2. -/
theorem bitExpandPadQuery_spec {Stmt Rand : Type*} [Fintype Rand]
    {proofSize answerBits queryCount queryCount' : ℕ}
    (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)
    (hquery : queryCount * answerBits ≤ queryCount') :
    (∀ φ, (bitExpandPadQuery V hquery).HasValidProof φ ↔ V.HasValidProof φ) ∧
      (V.CompletenessOne → (bitExpandPadQuery V hquery).CompletenessOne) ∧
      (∀ s, V.Soundness s → (bitExpandPadQuery V hquery).Soundness s) := by
  have hcollapse :
      ∀ π : QueryProof proofSize answerBits,
        collapseProofBits (expandProofSymbols π) = π := by
    intro π
    funext i
    simp [collapseProofBits, expandProofSymbols, symbolBitsEquiv]
  have haccept :
      ∀ (φ : Stmt) (π : QueryProof (proofSize * answerBits) 1) (R : Rand),
        (bitExpand V).accepts φ π R ↔
          V.accepts φ (collapseProofBits π) R := by
    intro φ π R
    unfold QueryPCPVerifier.accepts
    change V.acceptLocal φ R _ ↔ V.acceptLocal φ R _
    have hlocal :
        (fun j => symbolBitsEquiv answerBits (fun b =>
          (bitExpand V).localView φ π R (finProdFinEquiv (j, b)))) =
          V.localView φ (collapseProofBits π) R := by
      funext j
      change symbolBitsEquiv answerBits (fun b => π ((bitExpand V).query φ R
        (finProdFinEquiv (j, b)))) =
          symbolBitsEquiv answerBits
            (fun b => π (finProdFinEquiv (V.query φ R j, b)))
      congr 1
      funext b
      congr 1
      simp only [bitExpand]
      rw [Equiv.symm_apply_apply]
    rw [hlocal]
  have hbitValid :
      ∀ φ, (bitExpand V).HasValidProof φ ↔ V.HasValidProof φ := by
    intro φ
    constructor
    · rintro ⟨π, hπ⟩
      exact ⟨collapseProofBits π, hπ⟩
    · rintro ⟨π, hπ⟩
      refine ⟨expandProofSymbols π, ?_⟩
      change V.validProof φ (collapseProofBits (expandProofSymbols π))
      rw [hcollapse π]
      exact hπ
  have hvalid :
      ∀ φ, (bitExpandPadQuery V hquery).HasValidProof φ ↔ V.HasValidProof φ := by
    intro φ
    constructor
    · rintro ⟨π, hπ⟩
      exact (hbitValid φ).mp ⟨fun i => π (Fin.castSucc i), hπ⟩
    · intro hπ
      obtain ⟨π, hπ⟩ := (hbitValid φ).mpr hπ
      refine ⟨QueryProof.extendProofSize (proofSize * answerBits + 1) π, ?_⟩
      have hext :
          (fun i : Fin (proofSize * answerBits) =>
            QueryProof.extendProofSize
              (proofSize * answerBits + 1) π (Fin.castSucc i)) = π := by
        funext i
        simp [QueryProof.extendProofSize, i.isLt]
      change (bitExpand V).validProof φ
        (fun i => QueryProof.extendProofSize
          (proofSize * answerBits + 1) π (Fin.castSucc i))
      rw [hext]
      exact hπ
  refine ⟨hvalid, ?_, ?_⟩
  · intro hcomp φ hφvalid
    have hbitComp : (bitExpand V).CompletenessOne := by
      intro ψ hψ
      obtain ⟨π, hπ⟩ := hcomp ψ ((hbitValid ψ).mp hψ)
      refine ⟨expandProofSymbols π, fun R => ?_⟩
      rw [haccept, hcollapse π]
      exact hπ R
    obtain ⟨π, hπ⟩ :=
      hbitComp φ ((hbitValid φ).mpr ((hvalid φ).mp hφvalid))
    refine ⟨QueryProof.extendProofSize
      (proofSize * answerBits + 1) π, fun R => ?_⟩
    change ((bitExpand V).padQueryCount hquery).accepts φ
      (QueryProof.extendProofSize (proofSize * answerBits + 1) π) R
    rw [QueryPCPVerifier.padQueryCount_accepts]
    have hext :
        (fun i : Fin (proofSize * answerBits) =>
          QueryProof.extendProofSize
            (proofSize * answerBits + 1) π (Fin.castSucc i)) = π := by
      funext i
      simp [QueryProof.extendProofSize, i.isLt]
    rw [hext]
    exact hπ R
  · intro s hsound φ hno π
    have hbitSound : (bitExpand V).Soundness s := by
      intro ψ hψno ρ
      have hVno : ¬ V.HasValidProof ψ := fun h =>
        hψno ((hbitValid ψ).mpr h)
      have hprob :
          (bitExpand V).acceptanceProb ψ ρ =
            V.acceptanceProb ψ (collapseProofBits ρ) := by
        unfold QueryPCPVerifier.acceptanceProb
        apply congrArg Probability.eventProb
        funext R
        exact propext (haccept ψ ρ R)
      rw [hprob]
      exact hsound ψ hVno (collapseProofBits ρ)
    have hbitNo : ¬ (bitExpand V).HasValidProof φ :=
      fun h => hno ((hvalid φ).mpr ((hbitValid φ).mp h))
    change ((bitExpand V).padQueryCount hquery).acceptanceProb φ π ≤ s
    rw [QueryPCPVerifier.padQueryCount_acceptanceProb]
    exact hbitSound φ hbitNo (fun i => π (Fin.castSucc i))

/--
**Theorem 6.2 (Short PCPs)** of BSVW03, which is Theorem 1.1 of the introduction.

> There exist constants `β < 1`, `q < ∞`, and a function
> `r(n) = log n + O(√log n · log log n)` such that `SAT ∈ PCP_{1,β}[r,q]`. In
> particular the proof oracles have size `2^{r(n)} = n · 2^{Õ(√log n)}` on
> instances of length `n`.

The paper derives this "composing [Theorem 6.1] with standard inner verifiers (as in [6,3])".
Here the constant-error PCP is supplied by `PCP.MRTwoQuery.theorem6_main`; the proof normalizes
it to a binary alphabet, a fixed query count, a power-of-two random tape and proof size
`2^{r(n)}`, and proves the quantitative bounds. The module docstring lists the cited results that
theorem depends on.
-/
theorem theorem6_2 : Nonempty ShortPCPFamily := by
  classical
  obtain ⟨T⟩ := PCP.MRTwoQuery.theorem6_main
  obtain ⟨queryC, _hqueryC_pos, hqueryC⟩ := T.queryCount_bound
  obtain ⟨answerC, hanswerC_pos, hanswerC⟩ := T.answerBits_bound
  obtain ⟨queryCap, hqueryCap⟩ := exists_nat_gt queryC
  obtain ⟨answerCap, hanswerCap⟩ := exists_nat_gt answerC
  have hanswerCap_pos : 0 < answerCap := by
    have : (0 : ℝ) < answerCap := hanswerC_pos.trans hanswerCap
    exact_mod_cast this
  have hqueryNat : ∀ n, 2 ≤ n → T.queryCount n ≤ queryCap := by
    intro n hn2
    exact_mod_cast (le_trans (hqueryC n hn2) hqueryCap.le)
  have hanswerNat : ∀ n, 2 ≤ n → T.answerBits n ≤ answerCap := by
    intro n hn2
    exact_mod_cast (le_trans (hanswerC n hn2) hanswerCap.le)
  let q : ℕ :=
    max (max (T.queryCount 0 * T.answerBits 0)
      (T.queryCount 1 * T.answerBits 1)) (queryCap * answerCap)
  have hq_pos : 0 < q := by
    have hsource : 0 < T.queryCount 0 * T.answerBits 0 :=
      Nat.mul_pos (T.queryCount_pos 0) (T.answerBits_pos 0)
    exact hsource.trans_le (le_trans (le_max_left _ _) (le_max_left _ _))
  have hquery : ∀ n, T.queryCount n * T.answerBits n ≤ q := by
    intro n
    rcases n with _ | n
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    rcases n with _ | n
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact (Nat.mul_le_mul (hqueryNat (n + 2) (by omega))
      (hanswerNat (n + 2) (by omega))).trans (le_max_right _ _)
  let binarySize : ℕ → ℕ :=
    fun n => T.proofSize n * T.answerBits n + 1
  let randomBits : ℕ → ℕ :=
    fun n => max
      (PCP.BGHSV05.padRandExponent
        (@Fintype.card (T.Rand n) (T.randFintype n)) (1 / 2))
      (Nat.clog 2 (binarySize n))
  have hbinary_le : ∀ n, binarySize n ≤ 2 ^ randomBits n := by
    intro n
    exact (Nat.le_pow_clog (by norm_num) (binarySize n)).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  let normalizedVerifier : ∀ n,
      QueryPCPVerifier (SizedThreeSAT n) (2 ^ randomBits n) 1 q
        (Fin (2 ^ randomBits n)) := fun n => by
    letI : Fintype (T.Rand n) := T.randFintype n
    letI : Nonempty (T.Rand n) :=
      Fintype.card_pos_iff.mp (T.randCard_pos n)
    let B := bitExpandPadQuery (T.verifier n) (hquery n)
    let R : QueryPCPVerifier (SizedThreeSAT n) (binarySize n) 1 q
        (Fin (2 ^ randomBits n)) :=
      { query := fun φ z => B.query φ
          (PCP.BGHSV05.padMap (T.Rand n) (2 ^ randomBits n) z)
        acceptLocal := fun φ z => B.acceptLocal φ
          (PCP.BGHSV05.padMap (T.Rand n) (2 ^ randomBits n) z)
        validProof := B.validProof }
    exact R.padProofSize (hbinary_le n)
  have hrandomBitsBound : ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n →
      (randomBits n : ℝ) ≤
        PCP.logInputSize n +
          C * sqrtLog n * Real.log (PCP.logInputSize n + 2) := by
    obtain ⟨randomC, hrandomC_pos, hrandom⟩ := T.randomBits_bound
    obtain ⟨proofC, hproofC_pos, hproof⟩ := T.proofSize_bound
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hanswerCap_one : 1 ≤ answerCap := hanswerCap_pos
    have hlogAnswer_nonneg : 0 ≤ Real.log (answerCap : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hanswerCap_one)
    let K : ℝ := Real.log (answerCap : ℝ) / Real.log 2 + 2
    let D : ℝ := K + 2
    let C : ℝ := randomC + proofC + D / Real.log 3 + 1
    have hK_nonneg : 0 ≤ K := by
      dsimp [K]
      positivity
    have hD_nonneg : 0 ≤ D := by
      dsimp [D]
      linarith
    have htwo_le_D : (2 : ℝ) ≤ D := by
      dsimp [D]
      linarith
    have hC_pos : 0 < C := by
      dsimp [C]
      positivity
    refine ⟨C, hC_pos, ?_⟩
    intro n hn2
    let N := @Fintype.card (T.Rand n) (T.randFintype n)
    let P := T.proofSize n
    let a := T.answerBits n
    let L := PCP.MRTwoQuery.theorem7LogLogScale n
    have hS : (1 : ℝ) ≤ sqrtLog n := by
      have hinput : (1 : ℝ) ≤ PCP.logInputSize n := by
        rw [PCP.MRTwoQuery.theorem6_logInputSize_eq_logb hn2]
        calc
          (1 : ℝ) = Real.logb 2 (2 : ℝ) :=
            (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num)
              (by exact_mod_cast hn2)
      unfold sqrtLog
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hinput
    have hL_ge_log3 : Real.log 3 ≤ L :=
      PCP.MRTwoQuery.theorem6_logLogScale_ge_log_three hn2
    have hL_nonneg : 0 ≤ L := hlog3_pos.le.trans hL_ge_log3
    have hD_absorb : D ≤ D / Real.log 3 * L := by
      have hmul := mul_le_mul_of_nonneg_left hL_ge_log3
        (div_nonneg hD_nonneg hlog3_pos.le)
      have hcancel : D / Real.log 3 * Real.log 3 = D := by
        field_simp
      linarith
    have hCscale :
        ∀ x : ℝ, 0 ≤ x → x + D / Real.log 3 ≤ C →
          x * L + D ≤ C * sqrtLog n * L := by
      intro x hx hxC
      have hsmall : x * L + D ≤ (x + D / Real.log 3) * L := by
        nlinarith [hD_absorb]
      have hcoeff : (x + D / Real.log 3) * L ≤ C * L :=
        mul_le_mul_of_nonneg_right hxC hL_nonneg
      have hCS : C ≤ C * sqrtLog n := by
        calc
          C = C * 1 := by ring
          _ ≤ C * sqrtLog n := mul_le_mul_of_nonneg_left hS hC_pos.le
      have hscale : C * L ≤ C * sqrtLog n * L :=
        mul_le_mul_of_nonneg_right hCS hL_nonneg
      exact hsmall.trans (hcoeff.trans hscale)
    have hN_one : 1 ≤ N := T.randCard_pos n
    have hclogN : (Nat.clog 2 N : ℝ) ≤ Real.logb 2 N + 1 := by
      rw [← Real.natCeil_logb_natCast]
      exact (Nat.ceil_lt_add_one
        (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
          (by exact_mod_cast hN_one))).le
    have hpad :
        (PCP.BGHSV05.padRandExponent N (1 / 2) : ℝ) ≤
          Real.log (N : ℝ) / Real.log 2 + 2 := by
      norm_num [PCP.BGHSV05.padRandExponent]
      unfold Real.logb at hclogN
      linarith
    have hrandSource :
        Real.log (N : ℝ) / Real.log 2 ≤
          PCP.logInputSize n + randomC * L := by
      simpa [N, L] using hrandom n hn2
    have hrand :
        (PCP.BGHSV05.padRandExponent N (1 / 2) : ℝ) ≤
          PCP.logInputSize n + C * sqrtLog n * L := by
      have htailD : randomC * L + D ≤ C * sqrtLog n * L := by
        apply hCscale randomC hrandomC_pos.le
        dsimp [C]
        linarith [hproofC_pos]
      have htail : randomC * L + 2 ≤ C * sqrtLog n * L :=
        (add_le_add_right htwo_le_D _).trans htailD
      linarith
    have hP_pos : 0 < P := T.proofSize_pos n
    have ha_pos : 0 < a := T.answerBits_pos n
    have hbinary_double : P * a + 1 ≤ 2 * (P * a) := by
      have hPa_pos : 0 < P * a := Nat.mul_pos hP_pos ha_pos
      omega
    have hbinary_pos : (0 : ℝ) < (P * a + 1 : ℕ) := by positivity
    have hlogBinary :
        Real.log (P * a + 1 : ℕ) / Real.log 2 ≤
          1 + Real.log (P : ℝ) / Real.log 2 +
            Real.log (a : ℝ) / Real.log 2 := by
      have hlogle : Real.log (P * a + 1 : ℕ) ≤
          Real.log (2 * (P * a) : ℕ) :=
        Real.log_le_log hbinary_pos (by exact_mod_cast hbinary_double)
      have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlogle
      have hP_real : (0 : ℝ) < P := by exact_mod_cast hP_pos
      have ha_real : (0 : ℝ) < a := by exact_mod_cast ha_pos
      have htwo_real : (0 : ℝ) < 2 := by norm_num
      rw [show ((2 * (P * a) : ℕ) : ℝ) =
          (2 : ℝ) * (P : ℝ) * (a : ℝ) by push_cast; ring,
        Real.log_mul (mul_ne_zero htwo_real.ne' hP_real.ne') ha_real.ne',
        Real.log_mul htwo_real.ne' hP_real.ne'] at hdiv
      have hlogTwo_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
      field_simp [hlogTwo_ne] at hdiv ⊢
      nlinarith
    have hPBound :
        (P : ℝ) ≤ (n : ℝ) * Real.rpow 2 (proofC * L) := by
      simpa [P, L] using hproof n hn2
    have hlogP :
        Real.log (P : ℝ) / Real.log 2 ≤
          PCP.logInputSize n + proofC * L := by
      have hP_real : (0 : ℝ) < P := by exact_mod_cast hP_pos
      have hlogle := Real.log_le_log hP_real hPBound
      have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlogle
      rwa [PCP.MRTwoQuery.theorem6_log_tailEnvelope_eq hn2 proofC] at hdiv
    have haCap : a ≤ answerCap := by
      simpa [a] using hanswerNat n hn2
    have haCapR : (a : ℝ) ≤ (answerCap : ℝ) := by
      exact_mod_cast haCap
    have hloga :
        Real.log (a : ℝ) / Real.log 2 ≤
          Real.log (answerCap : ℝ) / Real.log 2 := by
      have ha_real : (0 : ℝ) < a := by exact_mod_cast ha_pos
      have hlogle := Real.log_le_log ha_real haCapR
      exact (div_le_div_iff_of_pos_right hlog2_pos).mpr hlogle
    have hbinary_one : (1 : ℝ) ≤ (P * a + 1 : ℕ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (P * a))
    have hclogBinary :
        (Nat.clog 2 (P * a + 1) : ℝ) ≤
          Real.log (P * a + 1 : ℕ) / Real.log 2 + 1 := by
      rw [← Real.natCeil_logb_natCast]
      exact (Nat.ceil_lt_add_one
        (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hbinary_one)).le
    have hbinary :
        (Nat.clog 2 (P * a + 1) : ℝ) ≤
          PCP.logInputSize n + C * sqrtLog n * L := by
      have hraw :
          (Nat.clog 2 (P * a + 1) : ℝ) ≤
            PCP.logInputSize n + proofC * L + K := by
        dsimp [K]
        linarith [hclogBinary, hlogBinary, hlogP, hloga]
      have htail : proofC * L + K ≤ C * sqrtLog n * L := by
        have hKD : K ≤ D := by dsimp [D]; linarith
        have hbase : proofC * L + K ≤ proofC * L + D :=
          add_le_add_right hKD _
        exact hbase.trans (hCscale proofC hproofC_pos.le (by
          dsimp [C]
          linarith [hrandomC_pos]))
      linarith
    dsimp only [randomBits, binarySize]
    rw [Nat.cast_max]
    change max (PCP.BGHSV05.padRandExponent N (1 / 2) : ℝ)
        (Nat.clog 2 (P * a + 1) : ℝ) ≤
      PCP.logInputSize n + C * sqrtLog n * L
    exact max_le hrand hbinary
  obtain ⟨randomBoundC, hrandomBoundC_pos, hrandomBits⟩ := hrandomBitsBound
  have hproofSizeBound : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ n, 2 ≤ n →
      ((2 ^ randomBits n : ℕ) : ℝ) ≤
        (n : ℝ) * Real.rpow 2
          (C * sqrtLog n * (Real.log (sqrtLog n + 2)) ^ c) := by
    refine ⟨2 * randomBoundC, 1, by positivity, by norm_num, ?_⟩
    intro n hn2
    have hinput_nonneg : 0 ≤ PCP.logInputSize n := by
      unfold PCP.logInputSize
      positivity
    have hS_nonneg : 0 ≤ sqrtLog n := sqrtLog_nonneg n
    have hsquare : (sqrtLog n) ^ 2 = PCP.logInputSize n :=
      Real.sq_sqrt hinput_nonneg
    have harg :
        PCP.logInputSize n + 2 ≤ (sqrtLog n + 2) ^ 2 := by
      nlinarith
    have hleft_pos : (0 : ℝ) < PCP.logInputSize n + 2 := by
      linarith
    have hlog :
        Real.log (PCP.logInputSize n + 2) ≤
          2 * Real.log (sqrtLog n + 2) := by
      have hmono := Real.log_le_log hleft_pos harg
      rw [Real.log_pow] at hmono
      norm_num at hmono ⊢
      exact hmono
    have hexp :
        (randomBits n : ℝ) ≤ PCP.logInputSize n +
          (2 * randomBoundC) * sqrtLog n *
            (Real.log (sqrtLog n + 2)) ^ (1 : ℝ) := by
      have hmult := mul_le_mul_of_nonneg_left hlog
        (mul_nonneg hrandomBoundC_pos.le hS_nonneg)
      rw [Real.rpow_one]
      nlinarith [hrandomBits n hn2, hmult]
    have hrpow := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbase :
        Real.rpow 2 (Real.logb 2 (n : ℝ)) = (n : ℝ) := by
      exact Real.rpow_logb (b := (2 : ℝ)) (x := (n : ℝ))
        (by norm_num) (by norm_num) hn_pos
    calc
      ((2 ^ randomBits n : ℕ) : ℝ) = (2 : ℝ) ^ randomBits n := by norm_num
      _ = Real.rpow 2 (randomBits n : ℝ) :=
        (Real.rpow_natCast 2 (randomBits n)).symm
      _ ≤ Real.rpow 2 (PCP.logInputSize n +
            (2 * randomBoundC) * sqrtLog n *
              (Real.log (sqrtLog n + 2)) ^ (1 : ℝ)) := hrpow
      _ = Real.rpow 2 (PCP.logInputSize n) *
            Real.rpow 2 ((2 * randomBoundC) * sqrtLog n *
              (Real.log (sqrtLog n + 2)) ^ (1 : ℝ)) :=
        Real.rpow_add (by norm_num) _ _
      _ = (n : ℝ) * Real.rpow 2
            ((2 * randomBoundC) * sqrtLog n *
              (Real.log (sqrtLog n + 2)) ^ (1 : ℝ)) := by
        rw [PCP.MRTwoQuery.theorem6_logInputSize_eq_logb hn2, hbase]
  refine ⟨{
    beta := 3 / 4
    beta_nonneg := by norm_num
    beta_lt_one := by norm_num
    q := q
    q_pos := hq_pos
    randomBits := randomBits
    proofSize := fun n => 2 ^ randomBits n
    verifier := normalizedVerifier
    validProof_iff := ?_
    completeness := ?_
    soundness := ?_
    proofSize_eq_pow_randomBits := fun _ => rfl
    randomBits_bound := ⟨randomBoundC, hrandomBoundC_pos, hrandomBits⟩
    proofSize_bound := hproofSizeBound
  }⟩
  · intro n φ
    letI : Fintype (T.Rand n) := T.randFintype n
    letI : Nonempty (T.Rand n) :=
      Fintype.card_pos_iff.mp (T.randCard_pos n)
    obtain ⟨hvalid, _hcomplete, _hsound⟩ :=
      bitExpandPadQuery_spec (T.verifier n) (hquery n)
    change (normalizedVerifier n).HasValidProof φ ↔ _
    dsimp only [normalizedVerifier]
    rw [QueryPCPVerifier.padProofSize_hasValidProof_iff]
    exact (hvalid φ).trans (T.validProof_iff_satisfiable n φ)
  · intro n
    letI : Fintype (T.Rand n) := T.randFintype n
    letI : Nonempty (T.Rand n) :=
      Fintype.card_pos_iff.mp (T.randCard_pos n)
    obtain ⟨_hvalid, hcomplete, _hsound⟩ :=
      bitExpandPadQuery_spec (T.verifier n) (hquery n)
    change (normalizedVerifier n).CompletenessOne
    dsimp only [normalizedVerifier]
    apply QueryPCPVerifier.padProofSize_completenessOne
    intro φ hφ
    obtain ⟨π, hπ⟩ := hcomplete (T.completeness n) φ hφ
    exact ⟨π, fun z => hπ (PCP.BGHSV05.padMap
      (T.Rand n) (2 ^ randomBits n) z)⟩
  · intro n
    letI : Fintype (T.Rand n) := T.randFintype n
    letI : Nonempty (T.Rand n) :=
      Fintype.card_pos_iff.mp (T.randCard_pos n)
    obtain ⟨_hvalid, _hcomplete, hsound⟩ :=
      bitExpandPadQuery_spec (T.verifier n) (hquery n)
    change (normalizedVerifier n).Soundness (3 / 4)
    dsimp only [normalizedVerifier]
    apply QueryPCPVerifier.padProofSize_soundness
    intro φ hno π
    have hbaseNo :
        ¬(bitExpandPadQuery (T.verifier n) (hquery n)).HasValidProof φ := by
      change ¬(bitExpandPadQuery (T.verifier n) (hquery n)).HasValidProof φ at hno
      exact hno
    have hbase := hsound (1 / 2) (T.soundness n) φ hbaseNo π
    have hpad := PCP.BGHSV05.eventProb_padMap_le
      (T.Rand n) (by positivity : 0 < 2 ^ randomBits n)
      (fun R => (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R)
    have hratio : (Fintype.card (T.Rand n) : ℝ) /
        ((2 ^ randomBits n : ℕ) : ℝ) ≤ (1 / 2 : ℝ) :=
      PCP.BGHSV05.card_div_two_pow_le_of_padRandExponent_le
        (T.Rand n) (1 / 2) (by norm_num) (le_max_left _ _)
    have hnonneg := Probability.eventProb_nonneg
      (fun R : T.Rand n =>
        (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R)
    have hratio_mul := mul_le_mul_of_nonneg_right hratio hnonneg
    have hfactor :
        (1 + (Fintype.card (T.Rand n) : ℝ) /
          ((2 ^ randomBits n : ℕ) : ℝ)) *
            Probability.eventProb (fun R : T.Rand n =>
              (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R) ≤
          3 / 4 := by
      calc
        (1 + (Fintype.card (T.Rand n) : ℝ) /
            ((2 ^ randomBits n : ℕ) : ℝ)) *
              Probability.eventProb (fun R : T.Rand n =>
                (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R) =
            Probability.eventProb (fun R : T.Rand n =>
                (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R) +
              (Fintype.card (T.Rand n) : ℝ) /
                ((2 ^ randomBits n : ℕ) : ℝ) *
                  Probability.eventProb (fun R : T.Rand n =>
                    (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R) := by
          ring
        _ ≤ Probability.eventProb (fun R : T.Rand n =>
                (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R) +
              (1 / 2) * Probability.eventProb (fun R : T.Rand n =>
                (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R) :=
            add_le_add_right hratio_mul _
        _ = (3 / 2) * Probability.eventProb (fun R : T.Rand n =>
              (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π R) := by
          ring
        _ ≤ (3 / 2) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hbase (by norm_num)
        _ = 3 / 4 := by norm_num
    change Probability.eventProb (fun z : Fin (2 ^ randomBits n) =>
      (bitExpandPadQuery (T.verifier n) (hquery n)).accepts φ π
        (PCP.BGHSV05.padMap (T.Rand n) (2 ^ randomBits n) z)) ≤ 3 / 4
    exact hpad.trans hfactor

end

end
end PCP.BSVW03
