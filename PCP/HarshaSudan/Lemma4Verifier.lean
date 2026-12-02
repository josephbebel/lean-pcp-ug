import PCP.HarshaSudan.MIPVerifier
import PCP.HarshaSudan.VerifierSizes
import PCP.HarshaSudan.CoefficientBox
import PCP.HarshaSudan.AnswerEncoding
import PCP.HarshaSudan.Encoded.Uniform.FrontierLengthCoins
import PCP.HarshaSudan.ExecutableThreeSATException
import PCP.HarshaSudan.AP.PrimeGapPCSCircuit
import PCP.HarshaSudan.GapPCS.Hardness
import PCP.HarshaSudan.FixedPointBitCircuit
import PCP.HarshaSudan.AP.FieldSchedule
import PCP.HarshaSudan.BinaryField.ModulusSearch
import PCP.HarshaSudan.Encoded.BinaryField.ModulusSourceRootPower
import PCP.HarshaSudan.Encoded.FrontierField.RootSearch
import PCP.HarshaSudan.Encoded.MIP.RandTape
import PCP.HarshaSudan.Encoded.MIP.OffGrid
import PCP.HarshaSudan.Encoded.MIP.FirstQuestion
import PCP.HarshaSudan.Encoded.MIP.PlaneQuestion
import PCP.HarshaSudan.Encoded.MIP.PointIndex
import PCP.HarshaSudan.Encoded.BooleanRule.ColorCode
import PCP.HarshaSudan.Encoded.Psi.Circuit
import PCP.HarshaSudan.Encoded.APPrime.SelectedPsi
import PCP.HarshaSudan.GapPCS.WireEquivalence
import PCP.HarshaSudan.Encoded.APPrimeGrid.Enum
import PCP.HarshaSudan.Encoded.APPrime.SelectedUpdateQuery
import PCP.BGHSV05.ConstraintCircuit.PolynomialCompiler
import PCP.Verifier.AsymptoticScale

attribute [local irreducible] PCP.HarshaSudan.BinaryPolynomial.frontierRootSearch

/-!
# Harsha–Sudan, Lemma 4: the randomness-efficient 3-prover MIP for SAT

This file assembles **Lemma 4** of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061).

> **Lemma 4** For every `ε, μ > 0`, `SAT ∈ MIP_{1,μ}[3, (3+ε) log n, poly log n]`.

Its proof (end of §3.4) is exactly: *"Combining this reduction [Lemma 10] with the MIP verifier
for GapPCS, we have a MIP verifier for SAT. … Thus, this MIP verifier has soundness as given by
Claim 12."* This file contains the verifier step and the asymptotic statements:

* `lemma4_explicit` — every quantity is an explicit parameter carrying the paper's own
  hypotheses; no `O`/`o` appears. It is `PCP.HarshaSudan.mipAccepts_of_isYes` (completeness) and
  `PCP.HarshaSudan.claim12_soundness` (soundness), transported across the bundling of the three
  oracles `(f, f_planes, f_varieties)` into a *single* three-prover strategy profile on one shared
  question/answer space (`HSQuestion`/`HSAnswer`/`HSProvers` below).
* `lemma4_explicit_sat` — the corrected direct APPrime-to-GapPCS Lemma 10 composed with that
  verifier at its exact dimensions, using the proved constant-fibre constraint selector.
* `lemma4` — the asymptotic statement at the parameters chosen in the proof of Lemma 4, at the
  *corrected* randomness coefficient `6 + ε` rather than the paper's `3 + ε`; see "The proof of
  `lemma4` and the paper's coefficient" below and `PCP/HarshaSudan/ERRATA.md` E163.
* `lemma4_paper` — the paper's own `(3+ε) log n` statement, derived from `lemma4_paper_cube`, which
  is a labelled `sorry`. It is not reachable by the paper's construction:
  `PCP.HarshaSudan.RandomnessObstruction` proves that the outer field must be a proper *subfield
  extension* of the routing field, so its degree is an integer at least `2` and the three `𝔽^m`
  samples alone cost `6 log₂ n` bits.

## The bundling

Step 3 of the MIP verifier says the verifier "Query `f(a)`, `f_planes(℘)` and `f_varieties(𝒱)`",
i.e. one query to each of three provers. `PCP.HarshaSudan.MIPVerifier` keeps the three oracles as
three separate function arguments of `mipAccepts`; Definition 3 (`PCP.HarshaSudan.MIPClass`) instead
wants **one** question type and **one** answer type shared by all `p` provers. The bundling is by
`Sum`:

* `HSQuestion F m r := (𝔽^m) ⊕ HSPlane F m ⊕ Variety F r m`
* `HSAnswer F m r := 𝔽 ⊕ MvPolynomial (Fin 2) F ⊕ MvPolynomial (Fin r) F`
* `HSProvers F m r := Fin 3 → HSQuestion F m r → HSAnswer F m r` is the semantic presentation.
  `HSBoundedQuestion` and `HSBoundedAnswer` restrict polynomial coordinates to the finite degree
  ranges the paper uses; `hsBooleanVerifier` encodes both randomness and answers into Definition
  3's bit-string interface.

`HSProvers.ofOracles` bundles an oracle triple into a strategy profile, and
`HSProvers.pointOracle`/`planesOracle`/`varietiesOracle` read it back. This is a **retraction,
not an equivalence** (`HSProvers.pointOracle_ofOracles` etc. are the `left_inv` half, and are
`rfl`): a strategy profile is free to answer a plane question with a *field element*, and every
such off-diagonal answer is collapsed to the default `0` by the read-back. That is exactly the
right modelling of a `Sum`-typed answer space — an ill-typed answer is one the verifier's circuit
`C` can and does reject — and it is the direction the two transports need: soundness quantifies
over *all* strategy profiles and is obtained by pushing each one to its oracle triple
(`hsAccepts` is *defined* through the read-back), while completeness needs only the section.

## Errata in §2 and §3.4

* **E1 (Lemma 4 vs. the end of its proof) — Lemma 4's statement and the last line of its own
  proof disagree, twice.** The statement is

  > SAT ∈ MIP_{1,μ}[3, (3+ε) log n, poly log n]

  while the proof's closing sentence is

  > Thus, SAT ∈ MIP_{1,½+μ}[(3+ε) log n, poly log n].

  The closing line (a) **drops the prover count `3`**, leaving a three-argument `MIP[·,·,·]`
  bracket with only two arguments — Definition 3 has no such form; and
  (b) writes the soundness as `½+μ` where the *immediately preceding* sentence of the same proof
  has just derived "the soundness of the MIP verifier is at most `δ + 4ε/δ + μ/3 ≤ μ`", i.e. `μ`.
  The `½+μ` is evidently copied from Theorem 2's PCP soundness, which is where
  the `½` legitimately appears (Lemma 6 is what introduces it). The proof of Theorem 2
  uses the *statement*, not the proof's closing line — it needs a
  3-prover MIP of soundness `μ` to feed Lemma 5 twice. **We formalize the statement**
  (`lemma4`/`lemma4_paper`: prover count `3`, soundness `μ`).

* **E2 (step 2 of the MIP verifier) — the `j`-selector is uniform-fibred, not a
  bijection.** Step 2 computes `j ∈ {1,…,t}` from `b, c`.  The corrected Lemma 10
  instance has ambient dimension `M = m+3` and `t = q^(m+2)`, so a bijection
  `(𝔽^M) ≃ Fin t` is impossible for `q ≥ 2`.  `PCP.HarshaSudan.UniformConstraintSelector` records
  the exact constant-fibre reindex `𝔽^M ≃ Fin t × Fin e`; its canonical `dropHead` constructor
  projects the tail of `b`, while the head of `b` and all of `c` remain independent randomness.
  `PCP.HarshaSudan.eventProb_jSel` proves the required uniform marginal from that reindex.

## The answer-size bound of §3.4, and whether `poly log n` follows

The complexity paragraph of §3.4 claims answer sizes "no more than `O((d r k^{1/r} + r)^r log q)`
bits". At the proof's parameters (proof of Lemma 4: `r = 1/ε`, `d, k, s ≤ b = (log n)^{3+1/ε}`,
`q = (log n)^{9+c₁+1/ε}`, `ε` a *constant*) this is
`O((d r k^{1/r} + r)^r log q)` with `d ≤ (log n)^{3+1/ε}`, `k^{1/r} = k^{ε} ≤ (log n)^{ε(3+1/ε)}`
and `r = 1/ε` constant, so the bracket is `(log n)^{3+1/ε+ε(3+1/ε)} · O(1)` and the whole bound is
`(log n)^{(1/ε)(3+1/ε+3ε+1)} · O(log log n)`. That is `poly log n` — **but only because `r = 1/ε`
is a constant**: the exponent of the bound is `r · (…)`, so it is `poly log n` with a degree that
blows up as `ε → 0` (consistent with the paper's "for every `ε, μ > 0`", where `ε` is fixed before
`n` grows). So `poly log n` does follow at the proof's parameters, in the
`∃ c k, a n ≤ c (log n)^k` sense that `lemma4` states — with `k` depending on `ε`. What does *not*
follow, and what the paper does not claim, is any uniformity in `ε`.

Note also that this bound is an assertion about the prescribed oracles only: the adversarial
`f_varieties` is an arbitrary function into `MvPolynomial (Fin r) F`, and erratum A11a of
`PCP.HarshaSudan.MIPVerifier` records that Claim 12's Event-3 analysis silently needs the degree
bound `r|S|d` on it. `lemma4_explicit` therefore carries `HSProversDegreeLE` as an explicit
hypothesis on the soundness side, exactly as `claim12_soundness` does.

## The proof of `lemma4` and the paper's coefficient

* **`lemma4`**, at `(6+ε) log n`, combines Lemma 10's reduction, its fixed-parameter composition
  with Claim 12, the rounded field/block schedule, the exact Boolean tape, the finite question and
  bounded answer alphabets, completeness for the prescribed oracles, soundness for every decoded
  Boolean strategy, and the assembly of the `MIPMembership` family.  Theorem 11 uses
  `exists_razSafra_planePointTest`, proved in `PCP.HarshaSudan.PlanePointTest`.

  The randomness accounting runs: `routeRandomBudget = (e·[𝔽:H])·(3(mm+3) + 2 + scale)` with
  `[𝔽:H] = 2` (`houterDegreeTwo`), so `routeRandomBudget_le` gives
  `6L + 6(L/scale) + O_scale(clog₂ L)` with `L = clog₂(C·n)`; `exists_eventual_clogLinearBound`
  kills the third term, `scale ≥ 100/ε₁` the second, and `exists_eventual_clogInputBound` turns
  `L` into `(1 + ε₁/100)·log₂ n`.  The answer budget is `hsAnswerBitBudget`, bounded by
  `hsAnswerBitBudget_le_pow` at the fixed exponent `scale² + 8·scale + 5`, with sufficiency of the
  budget proved by `card_hsBoundedAnswer_le_two_pow`.  The extra `q²` in the random budget is the
  independent plane coordinate needed to match Theorem 11; the paper's own fixed-basepoint count
  `3m log q + r log q` (§3.4) belongs to the fixed-basepoint sampler, which is unsound (see
  `PCP.HarshaSudan.MIPVerifier`).

* **`lemma4_paper_cube` is left as a `sorry`**, and the gap is not one of bookkeeping.
  `PCP.HarshaSudan.Obstruction.paper_schedule_infeasible`
  proves that no *integer* outer-field extension degree meets the paper's `(3+ε) log n` endpoint,
  and the proof of Lemma 26's "let `𝔽` be a field of size `q(n)` … such that `H ⊆ 𝔽`" forces the
  degree to be an integer while Lemma 26's `q ≥ c·m·h` forces the extension to be proper.  See
  `PCP/HarshaSudan/ERRATA.md` E163; reaching `(3+ε)` needs a derandomised low-degree test whose
  randomness is not `3m log q`, i.e. a different construction.
-/

namespace PCP.HarshaSudan
section

open MvPolynomial DHK

open scoped BigOperators
open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k s t r d : ℕ}

/-! ## A finite-probability helper -/

/-- An event that always happens has probability at least `1`. -/
theorem one_le_eventProb_of_forall {Ω : Type*} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop}
    (h : ∀ ω, E ω) : 1 ≤ eventProb E := by
  have h1 : eventProb (fun _ : Ω => True) = 1 := by
    rw [eventProb_const]
    simp [propIndicator]
  rw [← h1]
  exact eventProb_mono (fun ω _ => h ω)

/-- Exact Boolean encoding of the full-field verifier randomness. The supplied
field-word equivalence reads every coordinate independently, including the
on-grid tapes. -/
def fullMIPRandTapeEquiv (f m r : ℕ) (fieldBits : (Fin f → Bool) ≃ F) :
    RandTape (f * (3 * m + 2 + r)) ≃ FullMIPRand F m r :=
  (mipTapeSlots f (3 * m + 2 + r)).trans
    ((Equiv.arrowCongr (Equiv.refl (Fin (3 * m + 2 + r))) fieldBits).trans
      (fullMIPCoordinateEquiv F m r))

/-- Canonical enumeration of an `a`-bit answer by `Fin (2^a)`. -/
def answerFinEquiv (a : ℕ) : Answer a ≃ Fin (2 ^ a) :=
  Fintype.equivFinOfCardEq (by simp [Answer])

/-- Embed a finite answer carrier into `a` bits when its cardinality fits. -/
def finiteAnswerEncode {A : Type*} [Fintype A] {a : ℕ}
    (hcard : Fintype.card A ≤ 2 ^ a) (x : A) : Answer a :=
  (answerFinEquiv a).symm (Fin.castLE hcard (Fintype.equivFin A x))

/-- Decode the used prefix of the bit-answer alphabet, sending unused strings to a fixed valid
answer. -/
def finiteAnswerDecode {A : Type*} [Fintype A] {a : ℕ} (default : A)
    (bits : Answer a) : A :=
  let z := answerFinEquiv a bits
  if hz : z.val < Fintype.card A then
    (Fintype.equivFin A).symm ⟨z.val, hz⟩
  else default

/-- Honest finite answers survive Boolean encoding and decoding exactly. -/
@[simp] theorem finiteAnswerDecode_encode {A : Type*} [Fintype A] {a : ℕ}
    (default : A) (hcard : Fintype.card A ≤ 2 ^ a) (x : A) :
    finiteAnswerDecode default (finiteAnswerEncode hcard x) = x := by
  simp [finiteAnswerDecode, finiteAnswerEncode, answerFinEquiv]

/-! ## Bundling the three oracles into one three-prover strategy profile -/

/-- The three provers' shared question space (step 3 of the MIP verifier): a point `a ∈ 𝔽^m` for
`f`, a plane `℘` for `f_planes`, a variety `𝒱` for `f_varieties`. -/
abbrev HSQuestion (F : Type*) [Field F] (m r : ℕ) : Type _ :=
  (Fin m → F) ⊕ HSPlane F m ⊕ Variety F r m

/-- The finite question alphabet used by the Boolean verifier.  A variety question carries each
of its degree-`r|S|` coordinate polynomials in the corresponding finite polynomial set. -/
abbrev HSBoundedQuestion (F : Type*) [Field F] [Fintype F]
    (m r gridSize : ℕ) : Type _ :=
  (Fin m → F) ⊕ HSPlane F m ⊕
    (Fin m → ↥(degreeLEPolynomialFinset F r (r * gridSize)))

/-- Forget the coordinate degree certificates on a finite question. -/
def HSBoundedQuestion.toHSQuestion
    (q : HSBoundedQuestion F m r gridSize) : HSQuestion F m r :=
  Sum.map id (Sum.map id (fun V i => (V i).1)) q

/-- Truncate an arbitrary semantic question into the finite question alphabet.  Point and plane
questions are unchanged; an over-degree variety coordinate is replaced by zero. -/
def HSQuestion.toBounded (gridSize : ℕ) (q : HSQuestion F m r) :
    HSBoundedQuestion F m r gridSize :=
  match q with
  | Sum.inl x => Sum.inl x
  | Sum.inr (Sum.inl plane) => Sum.inr (Sum.inl plane)
  | Sum.inr (Sum.inr V) => Sum.inr (Sum.inr fun i =>
      if hi : (V i).totalDegree ≤ r * gridSize then
        ⟨V i, (mem_degreeLEPolynomialFinset _).mpr hi⟩
      else ⟨0, (mem_degreeLEPolynomialFinset _).mpr (by simp)⟩)

/-- The three provers' shared answer space (step 3 of the MIP verifier): a field element, a
bivariate polynomial, or an `r`-variate polynomial. -/
abbrev HSAnswer (F : Type*) [Field F] (r : ℕ) : Type _ :=
  F ⊕ MvPolynomial (Fin 2) F ⊕ MvPolynomial (Fin r) F

/-- The finite semantic answer alphabet enforced by the Boolean decoder: a field value, a
degree-`d` plane polynomial, or a degree-`r|S|d` variety polynomial. -/
abbrev HSBoundedAnswer (F : Type*) [Field F] [Fintype F]
    (r d gridSize : ℕ) : Type _ :=
  F ⊕ ↥(degreeLEPolynomialFinset F 2 d) ⊕
    ↥(degreeLEPolynomialFinset F r (r * gridSize * d))

/-! ### A coefficient-local bounded-answer encoding

`finiteAnswerDecode` above is an arbitrary enumeration of the complete finite answer carrier.
It is adequate for cardinality and semantic arguments, but not for Definition 5's circuit-size
clause: one output coefficient could depend on every input bit.  The concrete verifier instead
uses the paper's computational representation, two tag bits followed by independently encoded
field coefficients. -/

/-- Forget the degree certificates of a bounded semantic answer. -/
def HSBoundedAnswer.toHSAnswer (x : HSBoundedAnswer F r d gridSize) : HSAnswer F r :=
  Sum.map id (Sum.map Subtype.val Subtype.val) x

/-- A fixed valid bounded answer, used for unused bit strings. -/
def HSBoundedAnswer.default (F : Type*) [Field F] [Fintype F] (r d gridSize : ℕ) :
    HSBoundedAnswer F r d gridSize :=
  Sum.inl 0

instance (f r d gridSize : ℕ) : NeZero (hsAnswerBitBudget f r d gridSize) :=
  ⟨by simp [hsAnswerBitBudget]⟩

/-- The bounded answer carrier is no larger than the sum of the two coefficient-box bounds and
the field-value summand. -/
theorem card_hsBoundedAnswer_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (r d gridSize : ℕ) :
    Fintype.card (HSBoundedAnswer F r d gridSize) ≤
      Fintype.card F + Fintype.card F ^ ((d + 1) ^ 2) +
        Fintype.card F ^ ((r * gridSize * d + 1) ^ r) := by
  simp only [HSBoundedAnswer, Fintype.card_sum, Fintype.card_coe]
  have hplane := degreeLEPolynomialFinset_card_le_pow_box F 2 d
  have hvariety := degreeLEPolynomialFinset_card_le_pow_box F r (r * gridSize * d)
  omega

/-- Over a field of size `2^f`, `hsAnswerBitBudget` bits encode every bounded answer. -/
theorem card_hsBoundedAnswer_le_two_pow (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (f r d gridSize : ℕ) (hfield : Fintype.card F = 2 ^ f) :
    Fintype.card (HSBoundedAnswer F r d gridSize) ≤
      2 ^ hsAnswerBitBudget f r d gridSize := by
  let e := 1 + (d + 1) ^ 2 + (r * gridSize * d + 1) ^ r
  have hbase : Fintype.card F ≤ Fintype.card F ^ e := by
    rw [hfield]
    simpa [e] using Nat.pow_le_pow_right (n := 2 ^ f) (by positivity)
      (show 1 ≤ 1 + (d + 1) ^ 2 + (r * gridSize * d + 1) ^ r by omega)
  have hplane : Fintype.card F ^ ((d + 1) ^ 2) ≤ Fintype.card F ^ e :=
    Nat.pow_le_pow_right Fintype.card_pos (by simp only [e]; omega)
  have hvariety : Fintype.card F ^ ((r * gridSize * d + 1) ^ r) ≤
      Fintype.card F ^ e :=
    Nat.pow_le_pow_right Fintype.card_pos (by simp only [e]; omega)
  refine (card_hsBoundedAnswer_le F r d gridSize).trans ?_
  calc
    Fintype.card F + Fintype.card F ^ ((d + 1) ^ 2) +
        Fintype.card F ^ ((r * gridSize * d + 1) ^ r) ≤
        4 * Fintype.card F ^ e := by omega
    _ = 2 ^ hsAnswerBitBudget f r d gridSize := by
      simp only [hsAnswerBitBudget, hsAnswerCoeffCount, hfield, e]
      ring

/-- Decode one independently represented field coefficient. -/
def decodeHSFieldBits {F : Type*} [Field F] [Fintype F] {f : ℕ}
    (fieldBits : Answer f ≃ F) (bits : Answer f) : F :=
  fieldBits bits

/-- Encode one field coefficient in its own `f`-bit slot. -/
def encodeHSFieldBits {K : Type*} [Field K] [Fintype K] {f : ℕ}
    (fieldBits : Answer f ≃ K) (x : K) : Answer f :=
  fieldBits.symm x

@[simp] theorem decodeHSFieldBits_encode
    {K : Type*} [Field K] [Fintype K] {f : ℕ}
    (fieldBits : Answer f ≃ K) (x : K) :
    decodeHSFieldBits fieldBits (encodeHSFieldBits fieldBits x) = x := by
  simp [decodeHSFieldBits, encodeHSFieldBits]

/-- Decode every equal-width coefficient slot in an answer payload. -/
def decodeHSFieldChunks {K : Type*} [Field K] [Fintype K] {f : ℕ}
    (fieldBits : Answer f ≃ K) (count : ℕ)
    (bits : Answer (count * f)) : Fin count → K :=
  fun i => decodeHSFieldBits fieldBits ((answerFlatten count f).symm bits i)

/-- Encoding and then independently decoding a field array is exact slot by slot. -/
@[simp] theorem decodeHSFieldChunks_encode
    {K : Type*} [Field K] [Fintype K] {f count : ℕ}
    (fieldBits : Answer f ≃ K) (values : Fin count → K) :
    decodeHSFieldChunks fieldBits count
        (answerFlatten count f (fun i => encodeHSFieldBits fieldBits (values i))) = values := by
  funext i
  simp [decodeHSFieldChunks, encodeHSFieldBits, decodeHSFieldBits]

/-- Slot zero, reserved for a field-valued answer. -/
def hsFieldAnswerSlot (r d gridSize : ℕ) : Fin (hsAnswerCoeffCount r d gridSize) :=
  ⟨0, by simp [hsAnswerCoeffCount]⟩

theorem hsPlaneCoeffCount_le (r d gridSize : ℕ) :
    (d + 1) ^ 2 ≤ hsAnswerCoeffCount r d gridSize := by
  simp only [hsAnswerCoeffCount]
  omega

theorem hsVarietyCoeffCount_le (r d gridSize : ℕ) :
    (r * gridSize * d + 1) ^ r ≤ hsAnswerCoeffCount r d gridSize := by
  simp [hsAnswerCoeffCount]

/-- Raw coefficient array used by the computational answer encoder.  Polynomial variants use
the initial part of the common payload; unused slots are canonical zero. -/
def hsEncodedAnswerFields {K : Type*} [Field K] [Fintype K]
    {r d gridSize : ℕ} (x : HSBoundedAnswer K r d gridSize) :
    Fin (hsAnswerCoeffCount r d gridSize) → K :=
  match x with
  | Sum.inl value => fun i => if i = hsFieldAnswerSlot r d gridSize then value else 0
  | Sum.inr (Sum.inl plane) => fun i =>
      if hi : i.val < (d + 1) ^ 2 then
        encodeHSCoefficientBox (dd := d) plane.1
          ((hsCoefficientBoxFinEquiv 2 d).symm ⟨i.val, hi⟩)
      else 0
  | Sum.inr (Sum.inr variety) => fun i =>
      if hi : i.val < (r * gridSize * d + 1) ^ r then
        encodeHSCoefficientBox (dd := r * gridSize * d) variety.1
          ((hsCoefficientBoxFinEquiv r (r * gridSize * d)).symm ⟨i.val, hi⟩)
      else 0

/-- The answer tag `00` of a field-valued answer. -/
def hsFieldAnswerTag : Answer 2 := fun _ => false

/-- The answer tag `10` of a plane-polynomial answer. -/
def hsPlaneAnswerTag : Answer 2 := Fin.cases true (fun _ => false)

/-- The answer tag `01` of a variety-polynomial answer. -/
def hsVarietyAnswerTag : Answer 2 := Fin.cases false (fun _ => true)

instance (r d gridSize : ℕ) : NeZero (hsAnswerCoeffCount r d gridSize) :=
  ⟨by simp [hsAnswerCoeffCount]⟩

/-- The first component of `splitTape n m` reads the initial `n` bits. -/
theorem splitTape_fst_apply {n m : ℕ} (bits : Answer (n + m)) (i : Fin n) :
    (splitTape n m bits).1 i = bits (Fin.castAdd m i) := rfl

theorem splitTape_snd_apply {n m : ℕ} (bits : Answer (n + m)) (i : Fin m) :
    (splitTape n m bits).2 i = bits (Fin.natAdd n i) := rfl

/-- Select one answer tag and one independently encoded coefficient slot. -/
def hsTagAndCoefficient (f r d gridSize : ℕ)
    (slot : Fin (hsAnswerCoeffCount r d gridSize))
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) : Answer (2 + f) :=
  let parts := splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits
  (splitTape 2 f).symm
    (parts.1, (answerFlatten (hsAnswerCoeffCount r d gridSize) f).symm parts.2 slot)

/-- The input wires read by `hsTagAndCoefficient`: the two tag bits followed by the `f` bits of
the chosen coefficient slot (`hsTagAndCoefficientWires_apply`). -/
def hsTagAndCoefficientWires (f r d gridSize : ℕ)
    (slot : Fin (hsAnswerCoeffCount r d gridSize)) :
    Fin (2 + f) → Fin (hsAnswerBitBudget f r d gridSize) :=
  fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl tag => finSumFinEquiv (Sum.inl tag)
    | Sum.inr j => finSumFinEquiv (Sum.inr (finProdFinEquiv (slot, j)))

theorem hsTagAndCoefficientWires_apply (f r d gridSize : ℕ)
    (slot : Fin (hsAnswerCoeffCount r d gridSize))
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) :
    (fun i => bits (hsTagAndCoefficientWires f r d gridSize slot i)) =
      hsTagAndCoefficient f r d gridSize slot bits := by
  funext i
  generalize hi : finSumFinEquiv.symm i = q
  cases q with
  | inl tag =>
      have hii : i = finSumFinEquiv (Sum.inl tag) := by
        calc
          i = finSumFinEquiv (finSumFinEquiv.symm i) :=
            (finSumFinEquiv.apply_symm_apply i).symm
          _ = finSumFinEquiv (Sum.inl tag) := congrArg finSumFinEquiv hi
      rw [hii]
      simp [hsTagAndCoefficientWires, hsTagAndCoefficient, splitTape,
        answerFlatten]
      exact (splitTape_fst_apply bits tag).symm
  | inr j =>
      have hii : i = finSumFinEquiv (Sum.inr j) := by
        calc
          i = finSumFinEquiv (finSumFinEquiv.symm i) :=
            (finSumFinEquiv.apply_symm_apply i).symm
          _ = finSumFinEquiv (Sum.inr j) := congrArg finSumFinEquiv hi
      rw [hii]
      simp [hsTagAndCoefficientWires, hsTagAndCoefficient, splitTape,
        answerFlatten]
      exact (splitTape_snd_apply bits (finProdFinEquiv (slot, j))).symm

/-- Canonicalize one coefficient slot, returning zero when the answer tag does not select the
semantic component expected at this prover position. -/
def hsGuardedCoefficientFunction {K : Type*} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (guard : Answer 2 → Bool) :
    Answer (2 + f) → Answer f :=
  fun bits =>
    let parts := splitTape 2 f bits
    algBitEncodeField hK (if guard parts.1 then fieldBits parts.2 else 0)

theorem hsGuardedCoefficientFunction_apply
    {K : Type*} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (guard : Answer 2 → Bool)
    (tag : Answer 2) (payload : Answer f) :
    hsGuardedCoefficientFunction hK fieldBits guard
        ((splitTape 2 f).symm (tag, payload)) =
      algBitEncodeField hK
        (if guard tag then fieldBits payload else 0) := by
  simp [hsGuardedCoefficientFunction]


/-- Encode a bounded semantic answer using two tag bits and independent coefficient slots. -/
def encodeHSBoundedAnswerExactRaw
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f r d gridSize : ℕ} (fieldBits : Answer f ≃ K)
    (x : HSBoundedAnswer K r d gridSize) :
    Answer (hsAnswerBitBudget f r d gridSize) :=
  let tag := match x with
    | Sum.inl _ => hsFieldAnswerTag
    | Sum.inr (Sum.inl _) => hsPlaneAnswerTag
    | Sum.inr (Sum.inr _) => hsVarietyAnswerTag
  let payload := answerFlatten (hsAnswerCoeffCount r d gridSize) f
    (fun i => encodeHSFieldBits fieldBits (hsEncodedAnswerFields x i))
  (splitTape 2 (hsAnswerCoeffCount r d gridSize * f)).symm (tag, payload)

/-- Decode the computational answer layout. Every polynomial variant uses simplex decoding, so
even a malicious bit string denotes a degree-bounded answer. -/
def decodeHSBoundedAnswerExactRaw
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f : ℕ} (fieldBits : Answer f ≃ K) (r d gridSize : ℕ)
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) :
    HSBoundedAnswer K r d gridSize :=
  let count := hsAnswerCoeffCount r d gridSize
  let parts := splitTape 2 (count * f) bits
  let coeffs := decodeHSFieldChunks fieldBits count parts.2
  if parts.1 0 then
    Sum.inr (Sum.inl ⟨decodeHSCoefficientBox fun e =>
      coeffs (Fin.castLE (hsPlaneCoeffCount_le r d gridSize)
        (hsCoefficientBoxFinEquiv 2 d e)),
      (mem_degreeLEPolynomialFinset _).mpr (totalDegree_decodeHSCoefficientBox_le _)⟩)
  else if parts.1 1 then
    Sum.inr (Sum.inr ⟨decodeHSCoefficientBox fun e =>
      coeffs (Fin.castLE (hsVarietyCoeffCount_le r d gridSize)
        (hsCoefficientBoxFinEquiv r (r * gridSize * d) e)),
      (mem_degreeLEPolynomialFinset _).mpr (totalDegree_decodeHSCoefficientBox_le _)⟩)
  else Sum.inl (coeffs (hsFieldAnswerSlot r d gridSize))

/-- Size bound for guarded coefficient decoding followed by fixed-point evaluation. -/
def hsGuardedFixedPointEvalBitBound (count f n dd : ℕ) : ℕ :=
  count *
      ((f * 2 ^ (2 + f)) * (2 + f) +
        2 * (f * 2 ^ (2 + f)) + 2 * f) +
    hsFixedPointEvalBitBound count f n dd


/-! ### Exact semantic components of a raw answer -/

/-- The point prover reads precisely the `00` tag. -/
def hsFieldAnswerGuard (tag : Answer 2) : Bool :=
  !tag 0 && !tag 1

/-- The plane prover reads every tag whose first bit is set. -/
def hsPlaneAnswerGuard (tag : Answer 2) : Bool :=
  tag 0

/-- The variety prover reads precisely the `01` tag. -/
def hsVarietyAnswerGuard (tag : Answer 2) : Bool :=
  !tag 0 && tag 1

/-- Field-valued component selected by the bounded-answer decoder. -/
def decodeHSPointValueRaw
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f : ℕ} (fieldBits : Answer f ≃ K) (r d gridSize : ℕ)
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) : K :=
  Sum.elim id (fun _ => 0)
    (decodeHSBoundedAnswerExactRaw K fieldBits r d gridSize bits).toHSAnswer

/-- Plane-polynomial component selected by the bounded-answer decoder. -/
def decodeHSPlanePolynomialRaw
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f : ℕ} (fieldBits : Answer f ≃ K) (r d gridSize : ℕ)
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) :
    MvPolynomial (Fin 2) K :=
  Sum.elim (fun _ => 0) (Sum.elim id (fun _ => 0))
    (decodeHSBoundedAnswerExactRaw K fieldBits r d gridSize bits).toHSAnswer

/-- Variety-polynomial component selected by the bounded-answer decoder. -/
def decodeHSVarietyPolynomialRaw
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f : ℕ} (fieldBits : Answer f ≃ K) (r d gridSize : ℕ)
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) :
    MvPolynomial (Fin r) K :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id)
    (decodeHSBoundedAnswerExactRaw K fieldBits r d gridSize bits).toHSAnswer

/-- The point component is slot zero exactly when the field tag is selected. -/
theorem decodeHSPointValueRaw_eq
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f : ℕ} (fieldBits : Answer f ≃ K) (r d gridSize : ℕ)
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) :
    decodeHSPointValueRaw K fieldBits r d gridSize bits =
      if hsFieldAnswerGuard
          (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 then
        fieldBits
          ((answerFlatten (hsAnswerCoeffCount r d gridSize) f).symm
            (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).2
            (hsFieldAnswerSlot r d gridSize))
      else 0 := by
  by_cases hzero :
      (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 0
  <;> by_cases hone :
      (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 1
  <;> simp [decodeHSPointValueRaw, decodeHSBoundedAnswerExactRaw,
    HSBoundedAnswer.toHSAnswer, decodeHSFieldChunks, hsFieldAnswerGuard,
    decodeHSFieldBits, hzero, hone]

/-- The plane component is simplex decoding exactly when the first tag bit is set. -/
theorem decodeHSPlanePolynomialRaw_eq
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f : ℕ} (fieldBits : Answer f ≃ K) (r d gridSize : ℕ)
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) :
    decodeHSPlanePolynomialRaw K fieldBits r d gridSize bits =
      decodeHSCoefficientBox fun e : HSCoefficientBox 2 d =>
        if hsPlaneAnswerGuard
            (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 then
          fieldBits
            ((answerFlatten (hsAnswerCoeffCount r d gridSize) f).symm
              (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).2
              (Fin.castLE (hsPlaneCoeffCount_le r d gridSize)
                (hsCoefficientBoxFinEquiv 2 d e)))
        else 0 := by
  by_cases hzero :
      (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 0
  <;> by_cases hone :
      (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 1
  <;> simp [decodeHSPlanePolynomialRaw, decodeHSBoundedAnswerExactRaw,
    HSBoundedAnswer.toHSAnswer, decodeHSFieldChunks, hsPlaneAnswerGuard,
    decodeHSCoefficientBox, decodeHSFieldBits, hzero, hone]

/-- The variety component is simplex decoding exactly when the tag is `01`. -/
theorem decodeHSVarietyPolynomialRaw_eq
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f : ℕ} (fieldBits : Answer f ≃ K) (r d gridSize : ℕ)
    (bits : Answer (hsAnswerBitBudget f r d gridSize)) :
    decodeHSVarietyPolynomialRaw K fieldBits r d gridSize bits =
      decodeHSCoefficientBox fun e : HSCoefficientBox r (r * gridSize * d) =>
        if hsVarietyAnswerGuard
            (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 then
          fieldBits
            ((answerFlatten (hsAnswerCoeffCount r d gridSize) f).symm
              (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).2
              (Fin.castLE (hsVarietyCoeffCount_le r d gridSize)
                (hsCoefficientBoxFinEquiv r (r * gridSize * d) e)))
        else 0 := by
  by_cases hzero :
      (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 0
  <;> by_cases hone :
      (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 1
  <;> simp [decodeHSVarietyPolynomialRaw, decodeHSBoundedAnswerExactRaw,
    HSBoundedAnswer.toHSAnswer, decodeHSFieldChunks, hsVarietyAnswerGuard,
    decodeHSCoefficientBox, decodeHSFieldBits, hzero, hone]

/-- Size of the coefficient-local point-value decoder. -/
def hsPointValueCircuitBound (f : ℕ) : ℕ :=
  (f * 2 ^ (2 + f)) * (2 + f) +
    2 * (f * 2 ^ (2 + f)) + 2 * f + (2 + f)


/-- Embed a plane coefficient-box position into the common raw-answer payload. -/
def hsPlaneCoefficientSlot (r d gridSize : ℕ) (e : HSCoefficientBox 2 d) :
    Fin (hsAnswerCoeffCount r d gridSize) :=
  Fin.castLE (hsPlaneCoeffCount_le r d gridSize)
    (hsCoefficientBoxFinEquiv 2 d e)

/-- Embed a variety coefficient-box position into the common raw-answer payload. -/
def hsVarietyCoefficientSlot (r d gridSize : ℕ)
    (e : HSCoefficientBox r (r * gridSize * d)) :
    Fin (hsAnswerCoeffCount r d gridSize) :=
  Fin.castLE (hsVarietyCoeffCount_le r d gridSize)
    (hsCoefficientBoxFinEquiv r (r * gridSize * d) e)

/-- Substitute the decoded variety polynomial's values at the `k` interpolation nodes into the
selected GapPCS algebraic constraint. -/
def hsVarietyConstraintAlgCircuit
    {K : Type*} [Field K] [Fintype K]
    {k r d gridSize : ℕ} {S : Finset K}
    (A : PCP.BGHSV05.AlgCircuit K k) (E : Fin k ↪ (Fin r → S)) :
    PCP.BGHSV05.AlgCircuit K (hsAnswerCoeffCount r d gridSize) :=
  algCircuitSubstitute
    (fun i => hsFixedPointEvalAlgCircuit
      (hsVarietyCoefficientSlot r d gridSize) (node E i)) A

/-- The substituted constraint circuit is exactly constraint evaluation on all node values. -/
theorem hsVarietyConstraintAlgCircuit_eval
    {K : Type*} [Field K] [Fintype K]
    {k r d gridSize : ℕ} {S : Finset K}
    (A : PCP.BGHSV05.AlgCircuit K k) (E : Fin k ↪ (Fin r → S))
    (values : Fin (hsAnswerCoeffCount r d gridSize) → K) :
    (hsVarietyConstraintAlgCircuit (d := d) (gridSize := gridSize) A E).eval values =
      A.eval (fun i => MvPolynomial.eval (node E i)
        (decodeHSCoefficientBox fun e =>
          values (hsVarietyCoefficientSlot r d gridSize e))) := by
  rw [hsVarietyConstraintAlgCircuit, algCircuitSubstitute_eval]
  congr 1
  funext i
  rw [hsFixedPointEvalAlgCircuit_eval]

/-- Substituting the node evaluators grows algebraic size only by the rectangular coefficient
box size per input occurrence of the constraint. -/
theorem hsVarietyConstraintAlgCircuit_size_le
    {K : Type*} [Field K] [Fintype K]
    {k r d gridSize : ℕ} {S : Finset K}
    (A : PCP.BGHSV05.AlgCircuit K k) (E : Fin k ↪ (Fin r → S)) :
    (hsVarietyConstraintAlgCircuit (d := d) (gridSize := gridSize) A E).size ≤
      A.size * (4 * (r * gridSize * d + 1) ^ r + 1) := by
  unfold hsVarietyConstraintAlgCircuit
  apply algCircuitSubstitute_size_le
  · omega
  · intro i
    exact hsFixedPointEvalAlgCircuit_size_le
      (hsVarietyCoefficientSlot r d gridSize) (node E i)


/-- Uniform version of the selected-constraint bound using only the advertised algebraic size. -/
def hsUniformVarietyConstraintBitBound
    (f r d gridSize s : ℕ) : ℕ :=
  let count := hsAnswerCoeffCount r d gridSize
  let substitutionSize := s * (4 * (r * gridSize * d + 1) ^ r + 1)
  count *
      ((f * 2 ^ (2 + f)) * (2 + f) +
        2 * (f * 2 ^ (2 + f)) + 2 * f) +
    2 * substitutionSize *
      algCircuitBitCost f (count + substitutionSize)


/-! ### Four-field verdict assembly -/

/-- Select one prover's exact answer block from the flattened three-answer input. -/
def hsThreeAnswerBlockWires (A : ℕ) (prover : Fin 3) : Fin A → Fin (3 * A) :=
  fun bit => finProdFinEquiv (prover, bit)

theorem hsThreeAnswerBlockWires_flatten (A : ℕ)
    (answers : Fin 3 → Answer A) (prover : Fin 3) :
    (fun bit => answerFlatten 3 A answers (hsThreeAnswerBlockWires A prover bit)) =
      answers prover := by
  funext bit
  simp [hsThreeAnswerBlockWires, answerFlatten_apply]


/-- The two equality checks, the constraint-zero check, and their conjunction on four canonical
field values. -/
def hsFourFieldVerdictFunction
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] (f : ℕ) :
    Answer (4 * f) → Answer 1 :=
  fun bits _ =>
    let values := fun i : Fin 4 =>
      algBitDecodeField K f ((answerFlatten 4 f).symm bits i)
    decide (values 0 = values 1 ∧ values 0 = values 2 ∧ values 3 = 0)

@[simp] theorem hsFourFieldVerdictFunction_encode
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (values : Fin 4 → K) :
    hsFourFieldVerdictFunction K f
      (answerFlatten 4 f (fun i => algBitEncodeField hK (values i))) 0 =
      decide (values 0 = values 1 ∧ values 0 = values 2 ∧ values 3 = 0) := by
  simp only [hsFourFieldVerdictFunction,
    Equiv.symm_apply_apply]
  simp


/-- The intact off-grid verdict written on the three exact raw answer blocks. -/
def hsExactOffGridPredicate
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f k r : ℕ} (fieldBits : Answer f ≃ K) (d gridSize : ℕ)
    (A : PCP.BGHSV05.AlgCircuit K k)
    {S : Finset K} (E : Fin k ↪ (Fin r → S))
    (planeCoords : Fin 2 → K) (varietyCoords : Fin r → K)
    (answers : Fin 3 → Answer (hsAnswerBitBudget f r d gridSize)) : Prop :=
  let pointValue := decodeHSPointValueRaw K fieldBits r d gridSize (answers 0)
  let planeValue := MvPolynomial.eval planeCoords
    (decodeHSPlanePolynomialRaw K fieldBits r d gridSize (answers 1))
  let varietyPoly := decodeHSVarietyPolynomialRaw K fieldBits r d gridSize (answers 2)
  pointValue = planeValue ∧
    pointValue = MvPolynomial.eval varietyCoords varietyPoly ∧
      A.eval (fun i => MvPolynomial.eval (node E i) varietyPoly) = 0


/-- Select the exact coefficient-local prefix from each of three uniformly padded answers. -/
def hsThreeAnswerPrefixWires (A a : ℕ) (hbits : A ≤ a) :
    Fin (3 * A) → Fin (3 * a) :=
  fun wire =>
    let pair := finProdFinEquiv.symm wire
    finProdFinEquiv (pair.1, Fin.castLE hbits pair.2)

theorem hsThreeAnswerPrefixWires_flatten
    (A a : ℕ) (hbits : A ≤ a) (answers : Fin 3 → Answer a) :
    (fun wire => answerFlatten 3 a answers (hsThreeAnswerPrefixWires A a hbits wire)) =
      answerFlatten 3 A (fun i => answerPrefix hbits (answers i)) := by
  funext wire
  generalize hpair : finProdFinEquiv.symm wire = pair
  rcases pair with ⟨prover, bit⟩
  have hwire : wire = finProdFinEquiv (prover, bit) := by
    rw [← hpair]
    exact (finProdFinEquiv.apply_symm_apply wire).symm
  subst wire
  simp [hsThreeAnswerPrefixWires, answerPrefix]


/-- The exact decoder also accepts a larger uniform answer budget by reading its initial wires. -/
def decodeHSBoundedAnswerExact
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {f : ℕ} (fieldBits : Answer f ≃ K) (r d gridSize a : ℕ)
    (hbits : hsAnswerBitBudget f r d gridSize ≤ a)
    (bits : Answer a) : HSBoundedAnswer K r d gridSize :=
  decodeHSBoundedAnswerExactRaw K fieldBits r d gridSize (answerPrefix hbits bits)

/-- Honest bounded answers are padded into any common budget dominating their local layout. -/
def encodeHSBoundedAnswerExact
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f r d gridSize a : ℕ} (fieldBits : Answer f ≃ K)
    (x : HSBoundedAnswer K r d gridSize) : Answer a :=
    answerPad (encodeHSBoundedAnswerExactRaw fieldBits x)

/-- Honest answers survive the coefficient-local encoding and decoding exactly. -/
@[simp] theorem decodeHSBoundedAnswerExactRaw_encode
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f r d gridSize : ℕ} (fieldBits : Answer f ≃ K)
    (x : HSBoundedAnswer K r d gridSize) :
    decodeHSBoundedAnswerExactRaw K fieldBits r d gridSize
        (encodeHSBoundedAnswerExactRaw fieldBits x) = x := by
  rcases x with value | planeOrVariety
  · simp [decodeHSBoundedAnswerExactRaw, encodeHSBoundedAnswerExactRaw,
      hsFieldAnswerTag, hsEncodedAnswerFields, hsFieldAnswerSlot]
  · rcases planeOrVariety with plane | variety
    · have hcoeff :
        (fun e : HSCoefficientBox 2 d =>
          hsEncodedAnswerFields (r := r) (d := d) (gridSize := gridSize)
            (Sum.inr (Sum.inl plane))
            (Fin.castLE (hsPlaneCoeffCount_le r d gridSize)
              (hsCoefficientBoxFinEquiv 2 d e))) =
          encodeHSCoefficientBox (dd := d) plane.1 := by
        funext e
        simp only [hsEncodedAnswerFields, Fin.val_castLE,
          dite_eq_left (hsCoefficientBoxFinEquiv 2 d e).isLt,
          Fin.eta, Equiv.symm_apply_apply]
      simp [decodeHSBoundedAnswerExactRaw, encodeHSBoundedAnswerExactRaw,
        show hsPlaneAnswerTag 0 = true by decide, hcoeff,
        decodeHSCoefficientBox_encode plane.1
          ((mem_degreeLEPolynomialFinset _).mp plane.2)]
    · have hcoeff :
        (fun e : HSCoefficientBox r (r * gridSize * d) =>
          hsEncodedAnswerFields (r := r) (d := d) (gridSize := gridSize)
            (Sum.inr (Sum.inr variety))
            (Fin.castLE (hsVarietyCoeffCount_le r d gridSize)
              (hsCoefficientBoxFinEquiv r (r * gridSize * d) e))) =
          encodeHSCoefficientBox (dd := r * gridSize * d) variety.1 := by
        funext e
        simp only [hsEncodedAnswerFields, Fin.val_castLE,
          dite_eq_left (hsCoefficientBoxFinEquiv r (r * gridSize * d) e).isLt,
          Fin.eta, Equiv.symm_apply_apply]
      simp [decodeHSBoundedAnswerExactRaw, encodeHSBoundedAnswerExactRaw,
        show hsVarietyAnswerTag 0 = false by decide,
        show hsVarietyAnswerTag 1 = true by decide, hcoeff,
        decodeHSCoefficientBox_encode variety.1
          ((mem_degreeLEPolynomialFinset _).mp variety.2)]

@[simp] theorem decodeHSBoundedAnswerExact_encode
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f r d gridSize a : ℕ} (fieldBits : Answer f ≃ K)
    (hbits : hsAnswerBitBudget f r d gridSize ≤ a)
    (x : HSBoundedAnswer K r d gridSize) :
    decodeHSBoundedAnswerExact K fieldBits r d gridSize a hbits
        (encodeHSBoundedAnswerExact fieldBits x) = x := by
  simp [decodeHSBoundedAnswerExact, encodeHSBoundedAnswerExact]

/-- A three-prover strategy profile for the MIP verifier of §3.4; this is
`MIPVerifier.Provers 3 (HSQuestion F m r)` with `HSAnswer F r` in place of the bit-string answer
type (the bit-string encoding is `hsBooleanVerifier`). -/
abbrev HSProvers (F : Type*) [Field F] (m r : ℕ) : Type _ :=
  Fin 3 → HSQuestion F m r → HSAnswer F r

namespace HSProvers

variable (Prov : HSProvers F m r)

/-- Prover `0`'s answers, read back as the oracle `f` (ill-typed answers default to `0`). -/
def pointOracle : (Fin m → F) → F :=
  fun x => Sum.elim id (fun _ => 0) (Prov 0 (Sum.inl x))

/-- Prover `1`'s answers, read back as the oracle `f_planes` (ill-typed answers default to
`0`). -/
def planesOracle : PlanesOracle F m :=
  fun ℘ => Sum.elim (fun _ => 0) (Sum.elim id (fun _ => 0)) (Prov 1 (Sum.inr (Sum.inl ℘)))

/-- Prover `2`'s answers, read back as the oracle `f_varieties` (ill-typed answers default to
`0`). -/
def varietiesOracle : Variety F r m → MvPolynomial (Fin r) F :=
  fun V => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id) (Prov 2 (Sum.inr (Sum.inr V)))

/-- Bundle an oracle triple `(f, f_planes, f_varieties)` into a three-prover strategy profile:
every prover answers each question with the value its own oracle would give. -/
def ofOracles (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F) : HSProvers F m r :=
  fun _ => Sum.elim (fun x => Sum.inl (f x))
    (Sum.elim (fun ℘ => Sum.inr (Sum.inl (fp ℘))) (fun V => Sum.inr (Sum.inr (fv V))))

/-- Forget bounded-answer degree certificates pointwise to obtain a semantic prover profile. -/
def ofBoundedAnswers
    (Prov : Fin 3 → HSQuestion F m r → HSBoundedAnswer F r d gridSize) :
    HSProvers F m r :=
  fun i q => (Prov i q).toHSAnswer

omit [Fintype F] [DecidableEq F] in
@[simp] theorem pointOracle_ofOracles (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F) :
    (ofOracles f fp fv).pointOracle = f := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem planesOracle_ofOracles (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F) :
    (ofOracles (m := m) (r := r) f fp fv).planesOracle = fp := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem varietiesOracle_ofOracles (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F) :
    (ofOracles f fp fv).varietiesOracle = fv := rfl

end HSProvers

/-- The degree bounds Claim 12's analysis needs on the two polynomial-valued oracles
(erratum A11a of `PCP.HarshaSudan.MIPVerifier`), phrased on a bundled strategy profile. -/
def HSProversDegreeLE (S : Finset F) (d r : ℕ) (Prov : HSProvers F m r) : Prop :=
  PlanesOracleDegreeLE Prov.planesOracle d ∧
    ∀ V : Variety F r m, (Prov.varietiesOracle V).totalDegree ≤ r * S.card * d

omit [DecidableEq F] in
/-- Every bounded-answer prover profile satisfies Claim 12's two semantic degree conditions. -/
theorem HSProversDegreeLE.ofBoundedAnswers (S : Finset F) (d r : ℕ)
    (Prov : Fin 3 → HSQuestion F m r → HSBoundedAnswer F r d S.card) :
    HSProversDegreeLE S d r (HSProvers.ofBoundedAnswers Prov) := by
  constructor
  · intro plane
    rcases hanswer : Prov 1 (Sum.inr (Sum.inl plane)) with x | x
    · simp [HSProvers.planesOracle, HSProvers.ofBoundedAnswers,
        HSBoundedAnswer.toHSAnswer, hanswer]
    · rcases x with p | v
      · simpa [HSProvers.planesOracle, HSProvers.ofBoundedAnswers,
          HSBoundedAnswer.toHSAnswer, hanswer] using
          (mem_degreeLEPolynomialFinset p.1).mp p.2
      · simp [HSProvers.planesOracle, HSProvers.ofBoundedAnswers,
          HSBoundedAnswer.toHSAnswer, hanswer]
  · intro V
    rcases hanswer : Prov 2 (Sum.inr (Sum.inr V)) with x | x
    · simp [HSProvers.varietiesOracle, HSProvers.ofBoundedAnswers,
        HSBoundedAnswer.toHSAnswer, hanswer]
    · rcases x with p | v
      · simp [HSProvers.varietiesOracle, HSProvers.ofBoundedAnswers,
          HSBoundedAnswer.toHSAnswer, hanswer]
      · simpa [HSProvers.varietiesOracle, HSProvers.ofBoundedAnswers,
          HSBoundedAnswer.toHSAnswer, hanswer] using
          (mem_degreeLEPolynomialFinset v.1).mp v.2

/-- Decode every Boolean prover response into the finite bounded semantic alphabet. -/
def decodeHSProvers (S : Finset F) (d a : ℕ)
    (strat : MIPVerifier.Provers 3 (HSQuestion F m r) a) : HSProvers F m r :=
  HSProvers.ofBoundedAnswers fun i q =>
    finiteAnswerDecode (HSBoundedAnswer.default F r d S.card) (strat i q)

omit [DecidableEq F] in
/-- Every Boolean prover strategy decodes to a profile satisfying Claim 12's degree bounds. -/
theorem decodeHSProvers_degreeLE (S : Finset F) (d r a : ℕ)
    (strat : MIPVerifier.Provers 3 (HSQuestion F m r) a) :
    HSProversDegreeLE S d r (decodeHSProvers S d a strat) :=
  HSProversDegreeLE.ofBoundedAnswers S d r _

/-- Decode a strategy on the finite question alphabet through the coefficient-local
layout used by the Boolean verifier `hsBooleanVerifier`. -/
def decodeBoundedHSProvers {fBits : ℕ} (fieldBits : Answer fBits ≃ F)
    (S : Finset F) (d a : ℕ)
    (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (strat : MIPVerifier.Provers 3 (HSBoundedQuestion F m r S.card) a) :
    HSProvers F m r :=
  HSProvers.ofBoundedAnswers fun i q =>
    decodeHSBoundedAnswerExact F fieldBits r d S.card a hbits
      (strat i (HSQuestion.toBounded S.card q))

/-- Every strategy on the finite question alphabet still decodes to the degree conditions used
by Claim 12. -/
theorem decodeBoundedHSProvers_degreeLE {fBits : ℕ}
    (fieldBits : Answer fBits ≃ F) (S : Finset F) (d r a : ℕ)
    (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (strat : MIPVerifier.Provers 3 (HSBoundedQuestion F m r S.card) a) :
    HSProversDegreeLE S d r (decodeBoundedHSProvers fieldBits S d a hbits strat) :=
  HSProversDegreeLE.ofBoundedAnswers S d r _

/-- The bounded answer to an honest semantic query. -/
def honestBoundedAnswer (S : Finset F) (d r : ℕ) (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (fv : Variety F r m → MvPolynomial (Fin r) F)
    (hfp : PlanesOracleDegreeLE fp d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) :
    HSQuestion F m r → HSBoundedAnswer F r d S.card
  | Sum.inl x => Sum.inl (f x)
  | Sum.inr (Sum.inl plane) =>
      Sum.inr (Sum.inl ⟨fp plane, (mem_degreeLEPolynomialFinset _).mpr (hfp plane)⟩)
  | Sum.inr (Sum.inr V) =>
      Sum.inr (Sum.inr ⟨fv V, (mem_degreeLEPolynomialFinset _).mpr (hfv V)⟩)

/-- Encode the honest bounded answers as an `a`-bit three-prover strategy. -/
def encodeHonestHSProvers (S : Finset F) (d r a : ℕ)
    (hcard : Fintype.card (HSBoundedAnswer F r d S.card) ≤ 2 ^ a)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (hfp : PlanesOracleDegreeLE fp d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) :
    MIPVerifier.Provers 3 (HSQuestion F m r) a :=
  fun _ q => finiteAnswerEncode hcard (honestBoundedAnswer S d r f fp fv hfp hfv q)

omit [DecidableEq F] in
/-- Decoding the honest Boolean strategy recovers the original semantic oracle profile. -/
@[simp] theorem decodeHSProvers_encodeHonest (S : Finset F) (d r a : ℕ)
    (hcard : Fintype.card (HSBoundedAnswer F r d S.card) ≤ 2 ^ a)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (hfp : PlanesOracleDegreeLE fp d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) :
    decodeHSProvers S d a
        (encodeHonestHSProvers S d r a hcard f fp fv hfp hfv) =
      HSProvers.ofOracles f fp fv := by
  funext i q
  rcases q with x | q
  · simp [decodeHSProvers, encodeHonestHSProvers, HSProvers.ofBoundedAnswers,
      honestBoundedAnswer, HSBoundedAnswer.toHSAnswer, HSProvers.ofOracles]
  · rcases q with plane | V
    · simp [decodeHSProvers, encodeHonestHSProvers, HSProvers.ofBoundedAnswers,
        honestBoundedAnswer, HSBoundedAnswer.toHSAnswer, HSProvers.ofOracles]
    · simp [decodeHSProvers, encodeHonestHSProvers, HSProvers.ofBoundedAnswers,
        honestBoundedAnswer, HSBoundedAnswer.toHSAnswer, HSProvers.ofOracles]

/-- Encode the honest semantic oracles as a strategy on the finite question alphabet. -/
def encodeHonestBoundedHSProvers {fBits : ℕ} (fieldBits : Answer fBits ≃ F)
    (S : Finset F) (d r a : ℕ)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (hfp : PlanesOracleDegreeLE fp d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) :
    MIPVerifier.Provers 3 (HSBoundedQuestion F m r S.card) a :=
  fun _ q => encodeHSBoundedAnswerExact fieldBits
    (honestBoundedAnswer S d r f fp fv hfp hfv (HSBoundedQuestion.toHSQuestion q))

/-- The point oracle decoded from the honest finite strategy is the original point oracle. -/
@[simp] theorem decodeBoundedHSProvers_encodeHonest_pointOracle
    {fBits : ℕ} (fieldBits : Answer fBits ≃ F)
    (S : Finset F) (d r a : ℕ) (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (hfp : PlanesOracleDegreeLE fp d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) :
    (decodeBoundedHSProvers fieldBits S d a hbits
      (encodeHonestBoundedHSProvers fieldBits S d r a
        f fp fv hfp hfv)).pointOracle = f := by
  funext x
  simp [decodeBoundedHSProvers, encodeHonestBoundedHSProvers,
    HSProvers.ofBoundedAnswers, HSProvers.pointOracle, HSQuestion.toBounded,
    HSBoundedQuestion.toHSQuestion, honestBoundedAnswer, HSBoundedAnswer.toHSAnswer]

/-- The plane oracle decoded from the honest finite strategy is the original plane oracle. -/
@[simp] theorem decodeBoundedHSProvers_encodeHonest_planesOracle
    {fBits : ℕ} (fieldBits : Answer fBits ≃ F)
    (S : Finset F) (d r a : ℕ) (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (hfp : PlanesOracleDegreeLE fp d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d) :
    (decodeBoundedHSProvers fieldBits S d a hbits
      (encodeHonestBoundedHSProvers fieldBits S d r a
        f fp fv hfp hfv)).planesOracle = fp := by
  funext plane
  simp [decodeBoundedHSProvers, encodeHonestBoundedHSProvers,
    HSProvers.ofBoundedAnswers, HSProvers.planesOracle, HSQuestion.toBounded,
    HSBoundedQuestion.toHSQuestion, honestBoundedAnswer, HSBoundedAnswer.toHSAnswer]

/-- The variety oracle decoded from the honest finite strategy agrees with the original oracle on
every degree-`r|S|` variety, in particular on every variety queried by the verifier. -/
theorem decodeBoundedHSProvers_encodeHonest_varietiesOracle
    {fBits : ℕ} (fieldBits : Answer fBits ≃ F)
    (S : Finset F) (d r a : ℕ) (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (hfp : PlanesOracleDegreeLE fp d)
    (hfv : ∀ V : Variety F r m, (fv V).totalDegree ≤ r * S.card * d)
    (V : Variety F r m) (hV : V.DegreeLE (r * S.card)) :
    (decodeBoundedHSProvers fieldBits S d a hbits
      (encodeHonestBoundedHSProvers fieldBits S d r a
        f fp fv hfp hfv)).varietiesOracle V =
        fv V := by
  simp [decodeBoundedHSProvers, encodeHonestBoundedHSProvers,
    HSProvers.ofBoundedAnswers, HSProvers.varietiesOracle, HSQuestion.toBounded,
    HSBoundedQuestion.toHSQuestion, honestBoundedAnswer, HSBoundedAnswer.toHSAnswer]
  congr 1
  funext i
  simp [hV i]

/-- Acceptance of the three-prover MIP verifier of §3.4 against a bundled
strategy profile. -/
def hsAccepts (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t) (Prov : HSProvers F m r)
    (ω : MIPRand F m r S) : Prop :=
  mipAccepts I S E jSel Prov.pointOracle Prov.planesOracle Prov.varietiesOracle ω

/-- The acceptance probability of the three-prover MIP verifier against a bundled strategy
profile (`MIPVerifier.acceptanceProb` in the bundled setting). -/
def hsAcceptanceProb (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t) (Prov : HSProvers F m r) : ℝ :=
  eventProb (hsAccepts I S E jSel Prov)

/-- Acceptance of the Boolean-compatible full-field sampler against a bundled prover profile. -/
def hsFullAccepts (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (Prov : HSProvers F m r) (ω : FullMIPRand F m r) : Prop :=
  fullMIPAccepts I S E jSel Prov.pointOracle Prov.planesOracle Prov.varietiesOracle ω

/-- Acceptance probability of the full-field sampler. -/
def hsFullAcceptanceProb (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (Prov : HSProvers F m r) : ℝ :=
  eventProb (hsFullAccepts I S E jSel Prov)

open scoped Classical in
/-- The three finite questions issued by the full-field sampler. In the exceptional on-grid
case acceptance is automatic, so all three unused questions are set to the point question at
zero. -/
def hsFullQuestions (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (ω : FullMIPRand F m r) : Fin 3 → HSBoundedQuestion F m r S.card :=
  if hoff : ω.OffGrid S then
    let ω' := fullMIPRandOffGridEquiv S ⟨ω, hoff⟩
    ![HSQuestion.toBounded S.card (Sum.inl (mipPoint ω')),
      HSQuestion.toBounded S.card (Sum.inr (Sum.inl ω'.1.1)),
      HSQuestion.toBounded S.card (Sum.inr (Sum.inr (mipVariety I S E jSel ω')))]
  else fun _ => Sum.inl 0

/-- On off-grid tapes, the first semantic question is exactly the point tuple computed from the
same coefficient-encoded tape. -/
theorem hsFullQuestions_canonicalGrid_pointQuery
    (lower : List Bool) (m r N k s t : ℕ)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    [Fintype (AdjoinRoot (BinaryPolynomial.modulus lower))]
    [DecidableEq (AdjoinRoot (BinaryPolynomial.modulus lower))]
    (hcap : N ≤ 2 ^ lower.length) (hstrict : N < 2 ^ lower.length)
    (I : GapPCSInstance (AdjoinRoot (BinaryPolynomial.modulus lower)) m k s t)
    (E : Fin k ↪ (Fin r → canonicalGrid
      (BinaryPolynomial.quotientCoeffEquiv
        (BinaryPolynomial.modulus lower) lower.length
        (BinaryPolynomial.modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some
          (BinaryPolynomial.modulus_degree lower))) hcap))
    (jSel : UniformConstraintSelector
      (AdjoinRoot (BinaryPolynomial.modulus lower)) m t)
    (R : RandTape (lower.length * (3 * m + 2 + r)))
    (hoff : BinaryPolynomial.offGridProgram
      (UniqueGames.DKKMS.wirePair
        (UniqueGames.DKKMS.wirePair lower
          (UniqueGames.DKKMS.wirePair (List.replicate m false)
            (UniqueGames.DKKMS.wirePair (List.replicate N false) (List.ofFn R))))
        (List.replicate r false)) = [true]) :
    (hsFullQuestions I
      (canonicalGrid
        (BinaryPolynomial.quotientCoeffEquiv
          (BinaryPolynomial.modulus lower) lower.length
          (BinaryPolynomial.modulus_monic lower)
          (Polynomial.natDegree_eq_of_degree_eq_some
            (BinaryPolynomial.modulus_degree lower))) hcap)
      E jSel
      (fullMIPCoeffTapeEquiv (BinaryPolynomial.modulus lower) lower.length m r
        (BinaryPolynomial.modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some
          (BinaryPolynomial.modulus_degree lower)) R)) 0 =
      Sum.inl (fun i : Fin m =>
        AdjoinRoot.mk (BinaryPolynomial.modulus lower)
          (BinaryPolynomial.decode (BinaryPolynomial.frontierFieldSlot lower.length
            (BinaryPolynomial.planePointVectorProgram
              (UniqueGames.DKKMS.wirePair lower
                (UniqueGames.DKKMS.wirePair (List.replicate m false) (List.ofFn R)))) i.val))) := by
  let fieldBits := BinaryPolynomial.quotientCoeffEquiv
    (BinaryPolynomial.modulus lower) lower.length
    (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower))
  let S := canonicalGrid fieldBits hcap
  let ω := fullMIPCoeffTapeEquiv (BinaryPolynomial.modulus lower)
    lower.length m r (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower)) R
  have hω : ω.OffGrid S := by
    have h := (BinaryPolynomial.offGridProgram_reflect lower m r N R
      fieldBits hcap hstrict).mp hoff
    exact h
  have hquestion : (hsFullQuestions I S E jSel ω) 0 =
      Sum.inl (ω.1.1.pointAt ω.1.2) := by
    simp [hsFullQuestions, hω, fullMIPRandOffGridEquiv,
      HSQuestion.toBounded, mipPoint]
  rw [hquestion]
  congr 1
  funext i
  exact
    (BinaryPolynomial.planePointVectorProgram_reflect lower m r R i).symm

/-- The executable first question agrees with the full verifier at every
random tape, including the exceptional on-grid case, where it is the point question at zero. -/
theorem hsFullQuestions_canonicalGrid_firstQuestion
    (lower : List Bool) (m r N k s t : ℕ)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    [Fintype (AdjoinRoot (BinaryPolynomial.modulus lower))]
    [DecidableEq (AdjoinRoot (BinaryPolynomial.modulus lower))]
    (hcap : N ≤ 2 ^ lower.length) (hstrict : N < 2 ^ lower.length)
    (I : GapPCSInstance (AdjoinRoot (BinaryPolynomial.modulus lower)) m k s t)
    (E : Fin k ↪ (Fin r → canonicalGrid
      (BinaryPolynomial.quotientCoeffEquiv
        (BinaryPolynomial.modulus lower) lower.length
        (BinaryPolynomial.modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some
          (BinaryPolynomial.modulus_degree lower))) hcap))
    (jSel : UniformConstraintSelector
      (AdjoinRoot (BinaryPolynomial.modulus lower)) m t)
    (R : RandTape (lower.length * (3 * m + 2 + r))) :
    (hsFullQuestions I
      (canonicalGrid
        (BinaryPolynomial.quotientCoeffEquiv
          (BinaryPolynomial.modulus lower) lower.length
          (BinaryPolynomial.modulus_monic lower)
          (Polynomial.natDegree_eq_of_degree_eq_some
            (BinaryPolynomial.modulus_degree lower))) hcap)
      E jSel
      (fullMIPCoeffTapeEquiv (BinaryPolynomial.modulus lower) lower.length m r
        (BinaryPolynomial.modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some
          (BinaryPolynomial.modulus_degree lower)) R)) 0 =
      Sum.inl (fun i : Fin m =>
        AdjoinRoot.mk (BinaryPolynomial.modulus lower)
          (BinaryPolynomial.decode (BinaryPolynomial.frontierFieldSlot lower.length
            (BinaryPolynomial.firstQuestionProgram
              (UniqueGames.DKKMS.wirePair lower
                (UniqueGames.DKKMS.wirePair (List.replicate m false)
                  (UniqueGames.DKKMS.wirePair (List.replicate N false)
                    (UniqueGames.DKKMS.wirePair (List.replicate r false)
                      (List.ofFn R)))))) i.val))) := by
  let fieldBits := BinaryPolynomial.quotientCoeffEquiv
    (BinaryPolynomial.modulus lower) lower.length
    (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower))
  let S := canonicalGrid fieldBits hcap
  let ω := fullMIPCoeffTapeEquiv (BinaryPolynomial.modulus lower)
    lower.length m r (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower)) R
  let control := UniqueGames.DKKMS.wirePair lower
    (UniqueGames.DKKMS.wirePair (List.replicate m false)
      (UniqueGames.DKKMS.wirePair (List.replicate N false) (List.ofFn R)))
  have hflag := BinaryPolynomial.offGridFoldFlags_flag control r
  rw [← BinaryPolynomial.offGridProgram_eq] at hflag
  rcases hflag with hflag | hflag
  · have hq := hsFullQuestions_canonicalGrid_pointQuery lower m r N k s t
      hcap hstrict I E jSel R hflag
    rw [BinaryPolynomial.firstQuestionProgram_true _ _ _ _ _ hflag]
    exact hq
  · have hnot : ¬ω.OffGrid S := by
      intro hoff
      have htrue := (BinaryPolynomial.offGridProgram_reflect lower m r N R
        fieldBits hcap hstrict).mpr hoff
      erw [hflag] at htrue
      cases htrue
    have hq : (hsFullQuestions I S E jSel ω) 0 = Sum.inl 0 := by
      simp [hsFullQuestions, hnot]
    rw [BinaryPolynomial.firstQuestionProgram_false _ _ _ _ _ hflag]
    rw [hq]
    congr 1
    funext i
    simp [BinaryPolynomial.frontierFieldSlot, BinaryPolynomial.decode_zeroReplicate]

/-- The second query is the exact sampled plane on off-grid tapes. Its
executable key retains the constructor tag and all three sampled vectors;
on-grid it decodes to the verifier's point-zero question. -/
theorem hsFullQuestions_canonicalGrid_secondQuestion
    (lower : List Bool) (m r N k s t : ℕ)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    [Fintype (AdjoinRoot (BinaryPolynomial.modulus lower))]
    [DecidableEq (AdjoinRoot (BinaryPolynomial.modulus lower))]
    (hcap : N ≤ 2 ^ lower.length) (hstrict : N < 2 ^ lower.length)
    (I : GapPCSInstance (AdjoinRoot (BinaryPolynomial.modulus lower)) m k s t)
    (E : Fin k ↪ (Fin r → canonicalGrid
      (BinaryPolynomial.quotientCoeffEquiv
        (BinaryPolynomial.modulus lower) lower.length
        (BinaryPolynomial.modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some
          (BinaryPolynomial.modulus_degree lower))) hcap))
    (jSel : UniformConstraintSelector
      (AdjoinRoot (BinaryPolynomial.modulus lower)) m t)
    (R : RandTape (lower.length * (3 * m + 2 + r))) :
    let key := BinaryPolynomial.planeQuestionProgram
      (UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair (List.replicate m false)
        (UniqueGames.DKKMS.wirePair (List.replicate N false)
          (UniqueGames.DKKMS.wirePair (List.replicate r false) (List.ofFn R)))))
    (hsFullQuestions I
      (canonicalGrid
        (BinaryPolynomial.quotientCoeffEquiv
          (BinaryPolynomial.modulus lower) lower.length
          (BinaryPolynomial.modulus_monic lower)
          (Polynomial.natDegree_eq_of_degree_eq_some
            (BinaryPolynomial.modulus_degree lower))) hcap)
      E jSel
      (fullMIPCoeffTapeEquiv
        (BinaryPolynomial.modulus lower) lower.length m r
        (BinaryPolynomial.modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some
          (BinaryPolynomial.modulus_degree lower)) R)) 1 =
      if UniqueGames.DKKMS.wirePairPrefix key = [true] then
        Sum.inr (Sum.inl
          ((fun i : Fin m => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
              (BinaryPolynomial.decode
                (BinaryPolynomial.frontierFieldSlot lower.length (UniqueGames.DKKMS.wirePairSuffix key) i.val))),
           ((fun i : Fin m => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
              (BinaryPolynomial.decode
                (BinaryPolynomial.frontierFieldSlot lower.length (UniqueGames.DKKMS.wirePairSuffix key) (m + i.val)))),
            (fun i : Fin m => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
              (BinaryPolynomial.decode
                (BinaryPolynomial.frontierFieldSlot lower.length (UniqueGames.DKKMS.wirePairSuffix key)
                  (2 * m + i.val)))))))
      else Sum.inl 0 := by
  dsimp only
  let fieldBits := BinaryPolynomial.quotientCoeffEquiv
    (BinaryPolynomial.modulus lower) lower.length
    (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower))
  let S := canonicalGrid fieldBits hcap
  let ω := fullMIPCoeffTapeEquiv
    (BinaryPolynomial.modulus lower) lower.length m r
    (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower)) R
  let control := UniqueGames.DKKMS.wirePair lower
    (UniqueGames.DKKMS.wirePair (List.replicate m false)
      (UniqueGames.DKKMS.wirePair (List.replicate N false) (List.ofFn R)))
  have hflag := BinaryPolynomial.offGridFoldFlags_flag control r
  rw [← BinaryPolynomial.offGridProgram_eq] at hflag
  rcases hflag with hflag | hflag
  · have hoff : ω.OffGrid S :=
      (BinaryPolynomial.offGridProgram_reflect lower m r N R
        fieldBits hcap hstrict).mp hflag
    have hq : (hsFullQuestions I S E jSel ω) 1 = Sum.inr (Sum.inl ω.1.1) := by
      simp [hsFullQuestions, hoff, fullMIPRandOffGridEquiv,
        HSQuestion.toBounded]
    rw [hq]
    have hplane := BinaryPolynomial.planeQuestionProgram_true _ _ _ _ _ hflag
    rw [hplane]
    simp only [UniqueGames.DKKMS.wirePairPrefix_wirePair, UniqueGames.DKKMS.wirePairSuffix_wirePair, ↓reduceIte]
    congr 2
    simp only [List.length_replicate]
    exact (BinaryPolynomial.planeQuestionProgram_plane_reflect lower m r R).symm
  · have hnot : ¬ω.OffGrid S := by
      intro hoff
      have htrue := (BinaryPolynomial.offGridProgram_reflect lower m r N R
        fieldBits hcap hstrict).mpr hoff
      erw [hflag] at htrue
      cases htrue
    have hq : (hsFullQuestions I S E jSel ω) 1 = Sum.inl 0 := by
      simp [hsFullQuestions, hnot]
    rw [hq]
    have hplane := BinaryPolynomial.planeQuestionProgram_false _ _ _ _ _ hflag
    rw [hplane]
    simp

section PlaneQuestionKey


/-- Two random tapes have the same executable plane key
(`BinaryPolynomial.planeQuestionProgram`) exactly when they issue the same second question. -/
theorem hsFullQuestions_canonicalGrid_secondQuestion_key_iff
    (lower : List Bool) (m r N k s t : ℕ)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    [Fintype (AdjoinRoot (BinaryPolynomial.modulus lower))]
    [DecidableEq (AdjoinRoot (BinaryPolynomial.modulus lower))]
    (hcap : N ≤ 2 ^ lower.length) (hstrict : N < 2 ^ lower.length)
    (I : GapPCSInstance (AdjoinRoot (BinaryPolynomial.modulus lower)) m k s t)
    (E : Fin k ↪ (Fin r → canonicalGrid
      (BinaryPolynomial.quotientCoeffEquiv
        (BinaryPolynomial.modulus lower) lower.length
        (BinaryPolynomial.modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some
          (BinaryPolynomial.modulus_degree lower))) hcap))
    (jSel : UniformConstraintSelector
      (AdjoinRoot (BinaryPolynomial.modulus lower)) m t)
    (R T : RandTape (lower.length * (3 * m + 2 + r))) :
    let key : RandTape (lower.length * (3 * m + 2 + r)) → List Bool :=
      fun U => BinaryPolynomial.planeQuestionProgram
        (UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair (List.replicate m false)
          (UniqueGames.DKKMS.wirePair (List.replicate N false)
            (UniqueGames.DKKMS.wirePair (List.replicate r false) (List.ofFn U)))))
    let question := fun U : RandTape (lower.length * (3 * m + 2 + r)) =>
      (hsFullQuestions I
        (canonicalGrid
          (BinaryPolynomial.quotientCoeffEquiv
            (BinaryPolynomial.modulus lower) lower.length
            (BinaryPolynomial.modulus_monic lower)
            (Polynomial.natDegree_eq_of_degree_eq_some
              (BinaryPolynomial.modulus_degree lower))) hcap)
        E jSel (fullMIPCoeffTapeEquiv
          (BinaryPolynomial.modulus lower) lower.length m r
          (BinaryPolynomial.modulus_monic lower)
          (Polynomial.natDegree_eq_of_degree_eq_some
            (BinaryPolynomial.modulus_degree lower)) U)) 1
    key R = key T ↔ question R = question T := by
  dsimp only
  let bits := BinaryPolynomial.quotientCoeffEquiv
    (BinaryPolynomial.modulus lower) lower.length
    (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower))
  let S := canonicalGrid bits hcap
  let ωR := fullMIPCoeffTapeEquiv
    (BinaryPolynomial.modulus lower) lower.length m r
    (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower)) R
  let ωT := fullMIPCoeffTapeEquiv
    (BinaryPolynomial.modulus lower) lower.length m r
    (BinaryPolynomial.modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some
      (BinaryPolynomial.modulus_degree lower)) T
  let keyR := BinaryPolynomial.planeQuestionProgram
    (UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair (List.replicate m false)
      (UniqueGames.DKKMS.wirePair (List.replicate N false)
        (UniqueGames.DKKMS.wirePair (List.replicate r false) (List.ofFn R)))))
  let keyT := BinaryPolynomial.planeQuestionProgram
    (UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair (List.replicate m false)
      (UniqueGames.DKKMS.wirePair (List.replicate N false)
        (UniqueGames.DKKMS.wirePair (List.replicate r false) (List.ofFn T)))))
  have hR := hsFullQuestions_canonicalGrid_secondQuestion lower m r N k s t
    hcap hstrict I E jSel R
  have hT := hsFullQuestions_canonicalGrid_secondQuestion lower m r N k s t
    hcap hstrict I E jSel T
  constructor
  · intro hkey
    rw [hR, hT, hkey]
  · intro hq
    change keyR = keyT
    dsimp only [keyR, keyT]
    change (hsFullQuestions I S E jSel ωR) 1 =
      (hsFullQuestions I S E jSel ωT) 1 at hq
    let controlR := UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair (List.replicate m false)
      (UniqueGames.DKKMS.wirePair (List.replicate N false) (List.ofFn R)))
    let controlT := UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair (List.replicate m false)
      (UniqueGames.DKKMS.wirePair (List.replicate N false) (List.ofFn T)))
    have hflagR := BinaryPolynomial.offGridFoldFlags_flag controlR r
    have hflagT := BinaryPolynomial.offGridFoldFlags_flag controlT r
    rw [← BinaryPolynomial.offGridProgram_eq] at hflagR hflagT
    rcases hflagR with hflagR | hflagR <;>
      rcases hflagT with hflagT | hflagT
    · have hoffR : ωR.OffGrid S :=
        (BinaryPolynomial.offGridProgram_reflect lower m r N R
          bits hcap hstrict).mp hflagR
      have hoffT : ωT.OffGrid S :=
        (BinaryPolynomial.offGridProgram_reflect lower m r N T
          bits hcap hstrict).mp hflagT
      have hqr : (hsFullQuestions I S E jSel ωR) 1 =
          Sum.inr (Sum.inl ωR.1.1) := by
        simp [hsFullQuestions, hoffR, fullMIPRandOffGridEquiv,
          HSQuestion.toBounded]
      have hqt : (hsFullQuestions I S E jSel ωT) 1 =
          Sum.inr (Sum.inl ωT.1.1) := by
        simp [hsFullQuestions, hoffT, fullMIPRandOffGridEquiv,
          HSQuestion.toBounded]
      rw [hqr, hqt] at hq
      have hp : ωR.1.1 = ωT.1.1 :=
        Sum.inl.inj (Sum.inr.inj hq)
      have hcoords :
          (fullMIPCoordinateEquiv (AdjoinRoot (BinaryPolynomial.modulus lower))
            m r (fun j => bits (mipTapeSlots lower.length (3 * m + 2 + r) R j))).1.1 =
          (fullMIPCoordinateEquiv (AdjoinRoot (BinaryPolynomial.modulus lower))
            m r (fun j => bits (mipTapeSlots lower.length (3 * m + 2 + r) T j))).1.1 := by
        exact hp
      have hslots := BinaryPolynomial.planeQuestionSlots_eq_of_plane_eq
        lower.length m r bits R T hcoords
      have hprefix := BinaryPolynomial.planeQuestionPrefix_eq_of_slots
        lower m r R T hslots
      have hplaneR := BinaryPolynomial.planeQuestionProgram_true _ _ _ _ _ hflagR
      have hplaneT := BinaryPolynomial.planeQuestionProgram_true _ _ _ _ _ hflagT
      rw [hplaneR, hplaneT]
      simp only [List.length_replicate]
      rw [hprefix]
    · have hoffR : ωR.OffGrid S :=
        (BinaryPolynomial.offGridProgram_reflect lower m r N R
          bits hcap hstrict).mp hflagR
      have hnotT : ¬ωT.OffGrid S := by
        intro hoff
        have htrue := (BinaryPolynomial.offGridProgram_reflect lower m r N T
          bits hcap hstrict).mpr hoff
        erw [hflagT] at htrue
        cases htrue
      have hqr : (hsFullQuestions I S E jSel ωR) 1 =
          Sum.inr (Sum.inl ωR.1.1) := by
        simp [hsFullQuestions, hoffR, fullMIPRandOffGridEquiv,
          HSQuestion.toBounded]
      have hqt : (hsFullQuestions I S E jSel ωT) 1 = Sum.inl 0 := by
        simp [hsFullQuestions, hnotT]
      rw [hqr, hqt] at hq
      cases hq
    · have hnotR : ¬ωR.OffGrid S := by
        intro hoff
        have htrue := (BinaryPolynomial.offGridProgram_reflect lower m r N R
          bits hcap hstrict).mpr hoff
        erw [hflagR] at htrue
        cases htrue
      have hoffT : ωT.OffGrid S :=
        (BinaryPolynomial.offGridProgram_reflect lower m r N T
          bits hcap hstrict).mp hflagT
      have hqr : (hsFullQuestions I S E jSel ωR) 1 = Sum.inl 0 := by
        simp [hsFullQuestions, hnotR]
      have hqt : (hsFullQuestions I S E jSel ωT) 1 =
          Sum.inr (Sum.inl ωT.1.1) := by
        simp [hsFullQuestions, hoffT, fullMIPRandOffGridEquiv,
          HSQuestion.toBounded]
      rw [hqr, hqt] at hq
      cases hq
    · have hplaneR := BinaryPolynomial.planeQuestionProgram_false _ _ _ _ _ hflagR
      have hplaneT := BinaryPolynomial.planeQuestionProgram_false _ _ _ _ _ hflagT
      rw [hplaneR, hplaneT]

end PlaneQuestionKey

/-- Read a vector of Boolean answers as a semantic profile, using the coefficient-local bounded
decoder separately for each prover. -/
def hsProversOfAnswers {fBits : ℕ} (fieldBits : Answer fBits ≃ F)
    (S : Finset F) (d a : ℕ)
    (hbits : hsAnswerBitBudget fBits r d S.card ≤ a) (answers : Fin 3 → Answer a) :
    HSProvers F m r :=
  HSProvers.ofBoundedAnswers fun i _ =>
    decodeHSBoundedAnswerExact F fieldBits r d S.card a hbits (answers i)

/-- The raw three-answer predicate is exactly the semantic off-grid verifier at its queried
plane, variety, and selected algebraic constraint. -/
theorem hsExactOffGridPredicate_iff_mipAccepts
    {fBits : ℕ} (fieldBits : Answer fBits ≃ F)
    (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (d a : ℕ) (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (answers : Fin 3 → Answer a) (omega : MIPRand F m r S) :
    hsExactOffGridPredicate F fieldBits d S.card
        (I.A (jSel.index omega.1.1.2.1)) E omega.1.2 (omega.2 : Fin r → F)
        (fun i => answerPrefix hbits (answers i)) ↔
      mipAccepts I S E jSel
        (hsProversOfAnswers fieldBits S d a hbits answers).pointOracle
        (hsProversOfAnswers fieldBits S d a hbits answers).planesOracle
        (hsProversOfAnswers fieldBits S d a hbits answers).varietiesOracle omega := by
  simp [hsExactOffGridPredicate, mipAccepts, ldtAcceptsAt, hsProversOfAnswers,
    HSProvers.pointOracle, HSProvers.planesOracle, HSProvers.varietiesOracle,
    HSProvers.ofBoundedAnswers, decodeHSBoundedAnswerExact,
    decodeHSPointValueRaw, decodeHSPlanePolynomialRaw,
    decodeHSVarietyPolynomialRaw]
  constructor <;> rintro ⟨hplane, hvariety, hconstraint⟩
  · exact ⟨hplane.symm, hvariety.symm, hconstraint⟩
  · exact ⟨hplane.symm, hvariety.symm, hconstraint⟩

section SelectedSourceSemantic

namespace BinaryPolynomial

open PCP.BGHSV05 Polynomial

attribute [local irreducible] colorPsiGapPCSInstance

set_option maxHeartbeats 800000 in
/-- The emitted selected constraint tests exactly the APPrime evolution law on the same wires. -/
theorem selectedSourceWire_iff_APPrime {m : ℕ}
    (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [Fintype (AdjoinRoot (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length)
    (hmonic : (modulus inner).Monic)
    (hdegree : (modulus inner).natDegree = inner.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus inner)) ^ (i.val + 1)))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (TH : (Fin (m + 1) → AdjoinRoot (modulus inner)) →
      AdjoinRoot (modulus inner))
    (α : AdjoinRoot (modulus inner)) (L : ℕ)
    (fs : Fin (m + 4) → AdjoinRoot (modulus outer))
    (pointIndex : (Fin (m + 2) → AdjoinRoot (modulus outer)) ≃
      Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 2)))
    (enum : Fin (gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom)).card ≃
        gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
          (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom))
    (j : Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 2)))
    (w : QueryIdx (m + 2) (gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom)).card →
      AdjoinRoot (modulus outer)) :
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let I := colorAPPrimeInstance TH
      (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
      (colorPsiCanonicalCA inner hcap hmonic hdegree) α L
    ((colorPsiGapPCSInstance inner outer beta ι I fs pointIndex enum).A j).eval
        (fun i => w ((queryIdxEquiv (m + 2) (gridOf ι).card).symm i)) = 0 ↔
      APPrimeConstraintHolds (m + 2) (gridOf ι).card
        (apPrimeThat ι I) (apPrimePsiHat ι I) (apPrimeRhoLastHat ι I)
        (pointIndex.symm j) w := by
  dsimp only
  let ι := (AdjoinRoot.liftAlgHom (modulus inner)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  let I := colorAPPrimeInstance TH
    (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
    (colorPsiCanonicalCA inner hcap hmonic hdegree) α L
  have hwire := colorPsiGapPCSInstance_wire_iff inner outer beta
    he hcap hmonic hdegree htag hroot TH α L fs pointIndex enum j
    (fun i => w ((queryIdxEquiv (m + 2) (gridOf ι).card).symm i))
  have hψ : ∀ z,
      (polyCircuitIn (apPrimePsiHat ι I) (fun k => AlgCircuit.var k)).eval z =
        MvPolynomial.eval z (apPrimePsiHat ι I) := by
    intro z
    simp [eval_polyCircuitIn, AlgCircuit.eval]
  have hgeneric := eval_apPrimeGapPCSConstraintCircuit
    (m + 2) (gridOf ι).card (apPrimeThat ι I) (apPrimePsiHat ι I)
    (polyCircuitIn (apPrimePsiHat ι I) (fun k => AlgCircuit.var k))
    (apPrimeRhoLastHat ι I) hψ (pointIndex.symm j) w
  exact hwire.trans hgeneric

set_option maxHeartbeats 800000 in
/-- The full-field sampler's selected circuit has the paper's three off-grid checks. -/
theorem selectedSourceHSFullSemantic {m r f d : ℕ}
    (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [Fintype (AdjoinRoot (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length)
    (hmonic : (modulus inner).Monic)
    (hdegree : (modulus inner).natDegree = inner.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus inner)) ^ (i.val + 1)))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (TH : (Fin (m + 1) → AdjoinRoot (modulus inner)) →
      AdjoinRoot (modulus inner))
    (α : AdjoinRoot (modulus inner)) (L : ℕ)
    (fs : Fin (m + 4) → AdjoinRoot (modulus outer))
    (pointIndex : (Fin (m + 2) → AdjoinRoot (modulus outer)) ≃
      Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 2)))
    (enum : Fin (gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom)).card ≃
        gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
          (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom))
    (S : Finset (AdjoinRoot (modulus outer)))
    (E : Fin (gapPCSQueryCount (m + 2) (gridOf
      ((AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom)).card) ↪
      (Fin r → S))
    (fieldBits : Answer f ≃ AdjoinRoot (modulus outer))
    (answers : Fin 3 → Answer (hsAnswerBitBudget f r d S.card))
    (omega : FullMIPRand (AdjoinRoot (modulus outer)) (m + 3) r) :
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let I := colorAPPrimeInstance TH
      (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
      (colorPsiCanonicalCA inner hcap hmonic hdegree) α L
    let J := colorPsiGapPCSInstance inner outer beta ι I fs pointIndex enum
    let jSel := UniformConstraintSelector.dropHead
      (AdjoinRoot (modulus outer)) (m + 2) (tailEquiv := pointIndex)
    let variety := decodeHSVarietyPolynomialRaw
      (AdjoinRoot (modulus outer)) fieldBits r d S.card (answers 2)
    let w : QueryIdx (m + 2) (gridOf ι).card → AdjoinRoot (modulus outer) :=
      fun a => MvPolynomial.eval
        (node E (queryIdxEquiv (m + 2) (gridOf ι).card a)) variety
    let x : Fin (m + 2) → AdjoinRoot (modulus outer) :=
      fun i => omega.1.1.2.1 i.succ
    hsFullAccepts J S E jSel
      (hsProversOfAnswers fieldBits S d (hsAnswerBitBudget f r d S.card)
        (le_refl _) answers) omega ↔
      ¬ omega.OffGrid S ∨
        (decodeHSPointValueRaw (AdjoinRoot (modulus outer)) fieldBits r d S.card
            (answers 0) =
          MvPolynomial.eval omega.1.2
            (decodeHSPlanePolynomialRaw (AdjoinRoot (modulus outer)) fieldBits
              r d S.card (answers 1)) ∧
        decodeHSPointValueRaw (AdjoinRoot (modulus outer)) fieldBits r d S.card
            (answers 0) =
          MvPolynomial.eval omega.2 variety ∧
        APPrimeConstraintHolds (m + 2) (gridOf ι).card
          (apPrimeThat ι I) (apPrimePsiHat ι I) (apPrimeRhoLastHat ι I) x w) := by
  dsimp only
  by_cases hoff : omega.OffGrid S
  · let ι := (AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let I := colorAPPrimeInstance TH
      (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
      (colorPsiCanonicalCA inner hcap hmonic hdegree) α L
    let J := colorPsiGapPCSInstance inner outer beta ι I fs pointIndex enum
    let jSel := UniformConstraintSelector.dropHead
      (AdjoinRoot (modulus outer)) (m + 2) (tailEquiv := pointIndex)
    let omega' := fullMIPRandOffGridEquiv S ⟨omega, hoff⟩
    have hraw := hsExactOffGridPredicate_iff_mipAccepts fieldBits J S E jSel
      d (hsAnswerBitBudget f r d S.card) (le_refl _) answers omega'
    have hfullRaw :
        hsFullAccepts J S E jSel
            (hsProversOfAnswers fieldBits S d (hsAnswerBitBudget f r d S.card)
              (le_refl _) answers) omega ↔
          hsExactOffGridPredicate (AdjoinRoot (modulus outer)) fieldBits d S.card
            (J.A (jSel.index omega'.1.1.2.1)) E omega'.1.2
            (omega'.2 : Fin r → AdjoinRoot (modulus outer))
            (fun i => answerPrefix (le_refl _) (answers i)) := by
      rw [hraw]
      simp [hsFullAccepts, fullMIPAccepts, hoff, omega']
    let variety := decodeHSVarietyPolynomialRaw
      (AdjoinRoot (modulus outer)) fieldBits r d S.card (answers 2)
    let w : QueryIdx (m + 2) (gridOf ι).card → AdjoinRoot (modulus outer) :=
      fun a => MvPolynomial.eval
        (node E (queryIdxEquiv (m + 2) (gridOf ι).card a)) variety
    let x : Fin (m + 2) → AdjoinRoot (modulus outer) :=
      fun i => omega.1.1.2.1 i.succ
    have hIndex : jSel.index omega'.1.1.2.1 = pointIndex x := by
      rfl
    have hwireValues :
        (fun i => MvPolynomial.eval (node E i) variety) =
          (fun i => w ((queryIdxEquiv (m + 2) (gridOf ι).card).symm i)) := by
      funext i
      simp [w]
    have hwire := selectedSourceWire_iff_APPrime inner outer beta
      he hcap hmonic hdegree htag hroot TH α L fs pointIndex enum
      (pointIndex x) w
    have hx : pointIndex.symm (pointIndex x) = x := pointIndex.symm_apply_apply x
    have hans : ∀ i, answerPrefix (le_refl _) (answers i) = answers i := by
      intro i
      rfl
    simp only [hsExactOffGridPredicate, hans] at hfullRaw
    rw [hIndex, hwireValues] at hfullRaw
    dsimp only at hwire
    rw [hwire, hx] at hfullRaw
    simp only [omega', fullMIPRandOffGridEquiv, Equiv.coe_fn_mk] at hfullRaw
    simpa only [hoff, not_true_eq_false, false_or] using hfullRaw
  · simp [hsFullAccepts, fullMIPAccepts, hoff]


end BinaryPolynomial

end SelectedSourceSemantic


/-- One statement-independent size bound for all constraints of algebraic size at most `s`. -/
def hsUniformFullAcceptCircuitBound
    (fBits r d gridSize s : ℕ) : ℕ :=
  max
    (hsPointValueCircuitBound fBits +
      hsGuardedFixedPointEvalBitBound (hsAnswerCoeffCount r d gridSize) fBits 2 d +
      hsGuardedFixedPointEvalBitBound (hsAnswerCoeffCount r d gridSize) fBits r
        (r * gridSize * d) +
      hsUniformVarietyConstraintBitBound fBits r d gridSize s +
      ((2 ^ (4 * fBits)) * (4 * fBits) + 2 * (2 ^ (4 * fBits)) + 2) +
      7 * (3 * hsAnswerBitBudget fBits r d gridSize) + 10 * fBits)
    1

/-- Once the field tables and every parameter fit one answer-scale base, the complete
Harsha--Sudan decision circuit has one fixed-power bound. -/
theorem hsUniformFullAcceptCircuitBound_le_pow
    {A f r d gridSize s : ℕ}
    (hA : 2 ≤ A) (hr : 1 ≤ r)
    (hf : f ≤ A) (hrA : r ≤ A) (hd : d ≤ A)
    (hgrid : gridSize ≤ A) (hs : s ≤ A) (hfield : 2 ^ f ≤ A) :
    hsUniformFullAcceptCircuitBound f r d gridSize s ≤
      (A + 2) ^ (8 * r + 22) := by
  let B := A + 2
  have hB : 4 ≤ B := by omega
  have hpowMono : ∀ {x y : ℕ}, x ≤ y → B ^ x ≤ B ^ y := by
    intro x y hxy
    exact Nat.pow_le_pow_right (by omega) hxy
  have hadd : ∀ {x y ex ey E : ℕ},
      x ≤ B ^ ex → y ≤ B ^ ey → ex ≤ E → ey ≤ E →
        x + y ≤ B ^ (E + 1) := by
    intro x y ex ey E hx hy hex hey
    have hxE := hx.trans (hpowMono hex)
    have hyE := hy.trans (hpowMono hey)
    calc
      x + y ≤ 2 * B ^ E := by omega
      _ ≤ B * B ^ E := Nat.mul_le_mul_right (B ^ E) (by omega)
      _ = B ^ (E + 1) := by rw [pow_succ']
  have hmul : ∀ {x y ex ey : ℕ},
      x ≤ B ^ ex → y ≤ B ^ ey → x * y ≤ B ^ (ex + ey) := by
    intro x y ex ey hx hy
    calc
      x * y ≤ B ^ ex * B ^ ey := Nat.mul_le_mul hx hy
      _ = B ^ (ex + ey) := (pow_add B ex ey).symm
  have hone : 1 ≤ B ^ 0 := by simp
  have htwo : 2 ≤ B ^ 1 := by simpa using (show 2 ≤ B by omega)
  have hthree : 3 ≤ B ^ 1 := by simpa using (show 3 ≤ B by omega)
  have hfour : 4 ≤ B ^ 1 := by simpa using hB
  have hseven : 7 ≤ B ^ 2 := by nlinarith
  have hten : 10 ≤ B ^ 2 := by nlinarith
  have hfB : f ≤ B ^ 1 := by simpa using hf.trans (by omega)
  have hrB : r ≤ B ^ 1 := by simpa using hrA.trans (by omega)
  have hdB : d ≤ B ^ 1 := by simpa using hd.trans (by omega)
  have hgridB : gridSize ≤ B ^ 1 := by simpa using hgrid.trans (by omega)
  have hsB : s ≤ B ^ 1 := by simpa using hs.trans (by omega)
  have hfieldB : 2 ^ f ≤ B ^ 1 := by simpa using hfield.trans (by omega)
  let P := r * gridSize * d + 1
  have hproduct : r * gridSize * d ≤ B ^ 3 := by
    simpa [show 1 + 1 + 1 = 3 by omega] using hmul (hmul hrB hgridB) hdB
  have hP : P ≤ B ^ 4 := by
    dsimp only [P]
    exact hadd hproduct hone (by omega) (by omega)
  have hPpow : P ^ r ≤ B ^ (4 * r) := by
    calc
      P ^ r ≤ (B ^ 4) ^ r := Nat.pow_le_pow_left hP r
      _ = B ^ (4 * r) := (pow_mul B 4 r).symm
  have hdOne : d + 1 ≤ B ^ 1 := by
    rw [pow_one]
    dsimp only [B]
    omega
  have hdSquare : (d + 1) ^ 2 ≤ B ^ 2 := by
    calc
      (d + 1) ^ 2 ≤ (B ^ 1) ^ 2 := Nat.pow_le_pow_left hdOne 2
      _ = B ^ 2 := by ring
  let count := hsAnswerCoeffCount r d gridSize
  have hcountCore : count ≤ B ^ (4 * r + 2) := by
    dsimp only [count, hsAnswerCoeffCount]
    have hsmall : 1 + (d + 1) ^ 2 ≤ B ^ 3 :=
      hadd (E := 2) hone hdSquare (by omega) (by omega)
    exact hadd (E := 4 * r + 1) hsmall
      (by simpa [P] using hPpow) (by omega) (by omega)
  have hcount : count ≤ B ^ (4 * r + 4) :=
    hcountCore.trans (hpowMono (by omega))
  have hpowTag : 2 ^ (2 + f) ≤ B ^ 2 := by
    rw [pow_add]
    exact hmul hfour hfieldB
  have hguardMain : (f * 2 ^ (2 + f)) * (2 + f) ≤ B ^ 5 := by
    have hsum : 2 + f ≤ B ^ 2 := hadd htwo hfB (by omega) (by omega)
    exact (hmul (hmul hfB hpowTag) hsum).trans (hpowMono (by omega))
  have hguardMid : 2 * (f * 2 ^ (2 + f)) ≤ B ^ 4 := by
    exact (hmul htwo (hmul hfB hpowTag)).trans (hpowMono (by omega))
  have hguardTail : 2 * f ≤ B ^ 2 := hmul htwo hfB
  let guardBound :=
    (f * 2 ^ (2 + f)) * (2 + f) + 2 * (f * 2 ^ (2 + f)) + 2 * f
  have hguard : guardBound ≤ B ^ 7 := by
    dsimp only [guardBound]
    have hmainMid : (f * 2 ^ (2 + f)) * (2 + f) +
        2 * (f * 2 ^ (2 + f)) ≤ B ^ 6 :=
      hadd (E := 5) hguardMain hguardMid (by omega) (by omega)
    exact hadd (E := 6) hmainMid hguardTail (by omega) (by omega)
  have hunaryMain : (f * 2 ^ f) * f ≤ B ^ 3 := hmul (hmul hfB hfieldB) hfB
  have hunaryMid : 2 * (f * 2 ^ f) ≤ B ^ 3 := hmul htwo (hmul hfB hfieldB)
  have hunary : algBitUnaryTableBound f ≤ B ^ 5 := by
    dsimp only [algBitUnaryTableBound]
    have hmainMid : (f * 2 ^ f) * f + 2 * (f * 2 ^ f) ≤ B ^ 4 :=
      hadd (E := 3) hunaryMain hunaryMid (by omega) (by omega)
    exact hadd (E := 4) hmainMid hguardTail (by omega) (by omega)
  have hpowBinary : 2 ^ (f + f) ≤ B ^ 2 := by
    rw [pow_add]
    exact hmul hfieldB hfieldB
  have hfDouble : f + f ≤ B ^ 2 := hadd hfB hfB (by omega) (by omega)
  have hbinaryMain : (f * 2 ^ (f + f)) * (f + f) ≤ B ^ 5 :=
    hmul (hmul hfB hpowBinary) hfDouble
  have hbinaryMid : 2 * (f * 2 ^ (f + f)) ≤ B ^ 4 :=
    (hmul htwo (hmul hfB hpowBinary)).trans (hpowMono (by omega))
  have hbinary : algBitBinaryTableBound f ≤ B ^ 7 := by
    dsimp only [algBitBinaryTableBound]
    have hmainMid : (f * 2 ^ (f + f)) * (f + f) +
        2 * (f * 2 ^ (f + f)) ≤ B ^ 6 :=
      hadd (E := 5) hbinaryMain hbinaryMid (by omega) (by omega)
    exact hadd (E := 6) hmainMid hguardTail (by omega) (by omega)
  have hcountF : count * f ≤ B ^ (4 * r + 5) := by
    simpa [show (4 * r + 4) + 1 = 4 * r + 5 by omega] using hmul hcount hfB
  have htwoCountF : 2 * (count * f) ≤ B ^ (4 * r + 6) := by
    simpa [show 1 + (4 * r + 5) = 4 * r + 6 by omega] using hmul htwo hcountF
  have hthreeF : 3 * f ≤ B ^ 2 := hmul hthree hfB
  have hoperation : algBitBinaryTableBound f + 2 * (count * f) + 3 * f ≤
      B ^ (4 * r + 8) := by
    have hmain : algBitBinaryTableBound f + 2 * (count * f) ≤
        B ^ (4 * r + 7) :=
      hadd (E := 4 * r + 6) hbinary htwoCountF (by omega) (by omega)
    exact hadd (E := 4 * r + 7) hmain hthreeF (by omega) (by omega)
  have hdoubleOperation : 2 *
      (algBitBinaryTableBound f + 2 * (count * f) + 3 * f) ≤
      B ^ (4 * r + 9) := by
    simpa [show 1 + (4 * r + 8) = 4 * r + 9 by omega] using
      hmul htwo hoperation
  have hfUnary : f + (f + algBitUnaryTableBound f) ≤ B ^ 7 := by
    have hinner : f + algBitUnaryTableBound f ≤ B ^ 6 :=
      hadd (E := 5) hfB hunary (by omega) (by omega)
    exact hadd (E := 6) hfB hinner (by omega) (by omega)
  let evalInner := f + (f + algBitUnaryTableBound f) +
    2 * (algBitBinaryTableBound f + 2 * (count * f) + 3 * f)
  have hevalInner : evalInner ≤ B ^ (4 * r + 10) := by
    dsimp only [evalInner]
    exact hadd (E := 4 * r + 9) hfUnary hdoubleOperation (by omega) (by omega)
  have hevalTail : f + algBitUnaryTableBound f ≤ B ^ 6 :=
    hadd (E := 5) hfB hunary (by omega) (by omega)
  have hplaneEval : hsFixedPointEvalBitBound count f 2 d ≤ B ^ (4 * r + 13) := by
    dsimp only [hsFixedPointEvalBitBound]
    have hmain : (d + 1) ^ 2 * evalInner ≤ B ^ (4 * r + 12) := by
      simpa [show 2 + (4 * r + 10) = 4 * r + 12 by omega] using
        hmul hdSquare hevalInner
    exact hadd (E := 4 * r + 12) hmain hevalTail (by omega) (by omega)
  have hvarietyDegree : r * gridSize * d + 1 ≤ B ^ 4 := by simpa [P] using hP
  have hvarietyBox : (r * gridSize * d + 1) ^ r ≤ B ^ (4 * r) := by
    simpa [P] using hPpow
  have hvarietyEval : hsFixedPointEvalBitBound count f r (r * gridSize * d) ≤
      B ^ (8 * r + 11) := by
    dsimp only [hsFixedPointEvalBitBound]
    have hmain : (r * gridSize * d + 1) ^ r * evalInner ≤ B ^ (8 * r + 10) := by
      simpa [show 4 * r + (4 * r + 10) = 8 * r + 10 by omega] using
        hmul hvarietyBox hevalInner
    exact hadd (E := 8 * r + 10) hmain hevalTail (by omega) (by omega)
  have hcountGuard : count * guardBound ≤ B ^ (4 * r + 11) := by
    simpa [show (4 * r + 4) + 7 = 4 * r + 11 by omega] using hmul hcount hguard
  have hplaneGuarded : hsGuardedFixedPointEvalBitBound count f 2 d ≤
      B ^ (8 * r + 12) := by
    dsimp only [hsGuardedFixedPointEvalBitBound]
    exact hadd (E := 8 * r + 11) hcountGuard hplaneEval (by omega) (by omega)
  have hvarietyGuarded :
      hsGuardedFixedPointEvalBitBound count f r (r * gridSize * d) ≤
        B ^ (8 * r + 12) := by
    dsimp only [hsGuardedFixedPointEvalBitBound]
    exact hadd (E := 8 * r + 11) hcountGuard hvarietyEval (by omega) (by omega)
  have hpoint : hsPointValueCircuitBound f ≤ B ^ 8 := by
    dsimp only [hsPointValueCircuitBound]
    have htagWidth : 2 + f ≤ B ^ 2 := hadd htwo hfB (by omega) (by omega)
    exact hadd (E := 7) hguard htagWidth (by omega) (by omega)
  let substitutionSize := s * (4 * (r * gridSize * d + 1) ^ r + 1)
  have hfourP : 4 * (r * gridSize * d + 1) ^ r ≤ B ^ (4 * r + 1) := by
    simpa [show 1 + 4 * r = 4 * r + 1 by omega] using
      hmul (ex := 1) (ey := 4 * r) hfour hvarietyBox
  have hfourPOne : 4 * (r * gridSize * d + 1) ^ r + 1 ≤ B ^ (4 * r + 2) :=
    hadd (E := 4 * r + 1) hfourP hone (by omega) (by omega)
  have hsubstitution : substitutionSize ≤ B ^ (4 * r + 3) := by
    dsimp only [substitutionSize]
    simpa [show 1 + (4 * r + 2) = 4 * r + 3 by omega] using hmul hsB hfourPOne
  have hcountSub : count + substitutionSize ≤ B ^ (4 * r + 5) :=
    hadd (E := 4 * r + 4) hcount hsubstitution (by omega) (by omega)
  have hcostLive : 2 * ((count + substitutionSize) * f) ≤ B ^ (4 * r + 7) := by
    have hinner : (count + substitutionSize) * f ≤ B ^ (4 * r + 6) := by
      simpa [show (4 * r + 5) + 1 = 4 * r + 6 by omega] using hmul hcountSub hfB
    simpa [show 1 + (4 * r + 6) = 4 * r + 7 by omega] using hmul htwo hinner
  have hcost : algCircuitBitCost f (count + substitutionSize) ≤ B ^ (4 * r + 10) := by
    dsimp only [algCircuitBitCost]
    have h1 : f + algBitUnaryTableBound f ≤ B ^ 6 :=
      hadd (E := 5) hfB hunary (by omega) (by omega)
    have h2 : f + algBitUnaryTableBound f + algBitBinaryTableBound f ≤ B ^ 8 :=
      hadd (E := 7) h1 hbinary (by omega) (by omega)
    have h3 : f + algBitUnaryTableBound f + algBitBinaryTableBound f +
        2 * ((count + substitutionSize) * f) ≤ B ^ (4 * r + 8) :=
      hadd (E := 4 * r + 7) h2 hcostLive (by omega) (by omega)
    exact hadd (E := 4 * r + 9) h3 hthreeF (by omega) (by omega)
  have hconstraintCompiler : 2 * substitutionSize *
      algCircuitBitCost f (count + substitutionSize) ≤ B ^ (8 * r + 14) := by
    have htwoSub : 2 * substitutionSize ≤ B ^ (4 * r + 4) := by
      simpa [show 1 + (4 * r + 3) = 4 * r + 4 by omega] using
        hmul (ex := 1) (ey := 4 * r + 3) htwo hsubstitution
    simpa [show (4 * r + 4) + (4 * r + 10) = 8 * r + 14 by omega] using
      hmul htwoSub hcost
  have hconstraint : hsUniformVarietyConstraintBitBound f r d gridSize s ≤
      B ^ (8 * r + 15) := by
    dsimp only [hsUniformVarietyConstraintBitBound]
    change count * guardBound + 2 * substitutionSize *
      algCircuitBitCost f (count + substitutionSize) ≤ _
    exact hadd (E := 8 * r + 14) hcountGuard hconstraintCompiler (by omega) (by omega)
  have hpowVerdict : 2 ^ (4 * f) ≤ B ^ 4 := by
    calc
      2 ^ (4 * f) = (2 ^ f) ^ 4 := by rw [mul_comm, pow_mul]
      _ ≤ (B ^ 1) ^ 4 := Nat.pow_le_pow_left hfieldB 4
      _ = B ^ 4 := by ring
  have hfourF : 4 * f ≤ B ^ 2 := hmul hfour hfB
  have hverdictMain : 2 ^ (4 * f) * (4 * f) ≤ B ^ 6 := hmul hpowVerdict hfourF
  have hverdictMid : 2 * 2 ^ (4 * f) ≤ B ^ 5 := hmul htwo hpowVerdict
  have hverdict : (2 ^ (4 * f)) * (4 * f) + 2 * (2 ^ (4 * f)) + 2 ≤
      B ^ 8 := by
    have hmain : (2 ^ (4 * f)) * (4 * f) + 2 * (2 ^ (4 * f)) ≤ B ^ 7 :=
      hadd (E := 6) hverdictMain hverdictMid (by omega) (by omega)
    exact hadd (E := 7) hmain htwo (by omega) (by omega)
  have hanswer : hsAnswerBitBudget f r d gridSize ≤ B ^ (4 * r + 6) := by
    dsimp only [hsAnswerBitBudget]
    change 2 + count * f ≤ _
    exact hadd (E := 4 * r + 5) htwo hcountF (by omega) (by omega)
  have hoverhead : 7 * (3 * hsAnswerBitBudget f r d gridSize) + 10 * f ≤
      B ^ (4 * r + 10) := by
    have hthreeAnswer : 3 * hsAnswerBitBudget f r d gridSize ≤ B ^ (4 * r + 7) := by
      simpa [show 1 + (4 * r + 6) = 4 * r + 7 by omega] using hmul hthree hanswer
    have hsevenAnswer : 7 * (3 * hsAnswerBitBudget f r d gridSize) ≤
        B ^ (4 * r + 9) := by
      simpa [show 2 + (4 * r + 7) = 4 * r + 9 by omega] using
        hmul hseven hthreeAnswer
    have htenF : 10 * f ≤ B ^ 3 := hmul hten hfB
    exact hadd (E := 4 * r + 9) hsevenAnswer htenF (by omega) (by omega)
  dsimp only [hsUniformFullAcceptCircuitBound]
  apply max_le
  · have h1 : hsPointValueCircuitBound f +
        hsGuardedFixedPointEvalBitBound count f 2 d ≤ B ^ (8 * r + 13) :=
      hadd hpoint hplaneGuarded (by omega) (by omega)
    have h2 : hsPointValueCircuitBound f +
        hsGuardedFixedPointEvalBitBound count f 2 d +
        hsGuardedFixedPointEvalBitBound count f r (r * gridSize * d) ≤
          B ^ (8 * r + 14) :=
      hadd h1 hvarietyGuarded (by omega) (by omega)
    have h3 : hsPointValueCircuitBound f +
        hsGuardedFixedPointEvalBitBound count f 2 d +
        hsGuardedFixedPointEvalBitBound count f r (r * gridSize * d) +
        hsUniformVarietyConstraintBitBound f r d gridSize s ≤ B ^ (8 * r + 16) :=
      hadd h2 hconstraint (by omega) (by omega)
    have h4 : hsPointValueCircuitBound f +
        hsGuardedFixedPointEvalBitBound count f 2 d +
        hsGuardedFixedPointEvalBitBound count f r (r * gridSize * d) +
        hsUniformVarietyConstraintBitBound f r d gridSize s +
        ((2 ^ (4 * f)) * (4 * f) + 2 * (2 ^ (4 * f)) + 2) ≤
          B ^ (8 * r + 17) :=
      hadd h3 hverdict (by omega) (by omega)
    have hfinal := hadd (ex := 8 * r + 17) (ey := 4 * r + 10)
      (E := 8 * r + 21) h4 hoverhead (by omega) (by omega)
    simpa [B, count, Nat.add_assoc,
      show 8 * r + 21 + 1 = 8 * r + 22 by omega] using hfinal
  · have hfinal : B ^ 0 ≤ B ^ (8 * r + 22) := hpowMono (by omega)
    simpa [B] using hone.trans hfinal

/-- Normalize the uniform circuit bound by any answer budget that dominates a common base.
Only the displayed parameter bounds depend on the chosen parameter schedule. -/
theorem hsUniformFullAcceptCircuitBound_le_answer_pow
    {L f r d gridSize s a K : ℕ}
    (hL : 2 ≤ L) (hK : 1 ≤ K) (hr : 1 ≤ r)
    (hf : f ≤ L ^ K) (hrL : r ≤ L ^ K) (hd : d ≤ L ^ K)
    (hgrid : gridSize ≤ L ^ K) (hs : s ≤ L ^ K)
    (hfield : 2 ^ f ≤ L ^ K) (hanswer : L ≤ a) :
    hsUniformFullAcceptCircuitBound f r d gridSize s ≤
      (a + 2) ^ ((K + 1) * (8 * r + 22)) := by
  have hLK : 2 ≤ L ^ K := by
    calc
      2 ≤ L := hL
      _ = L ^ 1 := by simp
      _ ≤ L ^ K := Nat.pow_le_pow_right (by omega) hK
  have hcircuit := hsUniformFullAcceptCircuitBound_le_pow
    hLK hr hf hrL hd hgrid hs hfield
  have hbase : L ≤ a + 2 := hanswer.trans (Nat.le_add_right _ _)
  have hpowBase : L ^ K ≤ (a + 2) ^ K := Nat.pow_le_pow_left hbase K
  have htwoPow : 2 ≤ (a + 2) ^ K := by
    calc
      2 ≤ a + 2 := by omega
      _ = (a + 2) ^ 1 := by simp
      _ ≤ (a + 2) ^ K := Nat.pow_le_pow_right (by omega) hK
  have hbaseStep : L ^ K + 2 ≤ (a + 2) ^ (K + 1) := by
    calc
      L ^ K + 2 ≤ (a + 2) ^ K + (a + 2) ^ K := Nat.add_le_add hpowBase htwoPow
      _ = 2 * (a + 2) ^ K := by ring
      _ ≤ (a + 2) * (a + 2) ^ K := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 2) ^ (K + 1) := by rw [pow_succ']
  calc
    hsUniformFullAcceptCircuitBound f r d gridSize s ≤
        (L ^ K + 2) ^ (8 * r + 22) := hcircuit
    _ ≤ ((a + 2) ^ (K + 1)) ^ (8 * r + 22) :=
      Nat.pow_le_pow_left hbaseStep _
    _ = (a + 2) ^ ((K + 1) * (8 * r + 22)) :=
      (pow_mul (a + 2) (K + 1) (8 * r + 22)).symm

omit [DecidableEq F] in

/-- The full-field Harsha--Sudan verifier with exact Boolean randomness and bounded Boolean
answers.  The instance map lets the same verifier construction be used directly for a family of
statements, as required by `MIPMembership`. -/
def hsBooleanVerifier {Stmt : Type*} (fBits : ℕ)
    (fieldBits : (Fin fBits → Bool) ≃ F)
    (inst : Stmt → GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (d a : ℕ)
    (hbits : hsAnswerBitBudget fBits r d S.card ≤ a) :
    MIPVerifier 3 Stmt (HSBoundedQuestion F m r S.card) (fBits * (3 * m + 2 + r)) a where
  query := fun φ R =>
    hsFullQuestions (inst φ) S E jSel (fullMIPRandTapeEquiv fBits m r fieldBits R)
  accept := by
    classical
    exact fun φ R answers => decide (hsFullAccepts (inst φ) S E jSel
      (hsProversOfAnswers fieldBits S d a hbits answers)
      (fullMIPRandTapeEquiv fBits m r fieldBits R))


/-- Running the Boolean verifier against a strategy is exactly the full-field semantic verifier
against its bounded decoding. -/
theorem hsBooleanVerifier_accepts_iff {Stmt : Type*} (fBits : ℕ)
    (fieldBits : (Fin fBits → Bool) ≃ F)
    (inst : Stmt → GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (d a : ℕ)
    (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (φ : Stmt) (strat : MIPVerifier.Provers 3 (HSBoundedQuestion F m r S.card) a)
    (R : RandTape (fBits * (3 * m + 2 + r))) :
    (hsBooleanVerifier fBits fieldBits inst S E jSel d a hbits).accepts φ strat R ↔
      hsFullAccepts (inst φ) S E jSel
        (decodeBoundedHSProvers fieldBits S d a hbits strat)
        (fullMIPRandTapeEquiv fBits m r fieldBits R) := by
  classical
  let ω := fullMIPRandTapeEquiv fBits m r fieldBits R
  by_cases hoff : ω.OffGrid S
  · simp [MIPVerifier.accepts, hsBooleanVerifier, hsFullAccepts, fullMIPAccepts,
      hsProversOfAnswers, decodeBoundedHSProvers, HSProvers.ofBoundedAnswers,
      HSProvers.pointOracle, HSProvers.planesOracle, HSProvers.varietiesOracle,
      hsFullQuestions, HSQuestion.toBounded, mipAccepts, mipPoint, ldtAcceptsAt, hoff, ω]
  · simp [MIPVerifier.accepts, hsBooleanVerifier, hsFullAccepts, fullMIPAccepts,
      hsFullQuestions, hoff, ω]

/-- The exact Boolean random-tape encoding preserves the full sampler's acceptance probability. -/
theorem eventProb_hsFullAccepts_tape_eq (f : ℕ) (fieldBits : (Fin f → Bool) ≃ F)
    (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t) (Prov : HSProvers F m r) :
    eventProb (fun R : RandTape (f * (3 * m + 2 + r)) =>
      hsFullAccepts I S E jSel Prov (fullMIPRandTapeEquiv f m r fieldBits R)) =
        hsFullAcceptanceProb I S E jSel Prov := by
  exact eventProb_equiv (fullMIPRandTapeEquiv f m r fieldBits) _ _ (fun _ => Iff.rfl)

/-- The Boolean verifier's acceptance probability is exactly the semantic full-field
probability of the decoded strategy. -/
theorem hsBooleanVerifier_acceptanceProb_eq {Stmt : Type*} (fBits : ℕ)
    (fieldBits : (Fin fBits → Bool) ≃ F)
    (inst : Stmt → GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (d a : ℕ)
    (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (φ : Stmt) (strat : MIPVerifier.Provers 3 (HSBoundedQuestion F m r S.card) a) :
    (hsBooleanVerifier fBits fieldBits inst S E jSel d a hbits).acceptanceProb φ strat =
      hsFullAcceptanceProb (inst φ) S E jSel
        (decodeBoundedHSProvers fieldBits S d a hbits strat) := by
  unfold MIPVerifier.acceptanceProb
  simp_rw [hsBooleanVerifier_accepts_iff]
  exact eventProb_hsFullAccepts_tape_eq fBits fieldBits (inst φ) S E jSel _

/-- Perfect completeness of the Boolean verifier `hsBooleanVerifier` at fixed paper parameters. -/
theorem hsBooleanVerifier_completeness {Stmt : Type*} (fBits : ℕ)
    (fieldBits : (Fin fBits → Bool) ≃ F)
    (inst : Stmt → GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (d a : ℕ)
    (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (hr : 0 < r) (φ : Stmt) (hyes : (inst φ).IsYes d) :
    ∃ strat : MIPVerifier.Provers 3 (HSBoundedQuestion F m r S.card) a,
      1 ≤ (hsBooleanVerifier fBits fieldBits inst S E jSel d a hbits).acceptanceProb φ strat := by
  obtain ⟨f, fp, fv, hfp, hfv, hacc⟩ :=
    mipAccepts_of_isYes (inst φ) S E jSel hr hyes
  let strat := encodeHonestBoundedHSProvers fieldBits S d r a f fp fv hfp hfv
  refine ⟨strat, ?_⟩
  rw [hsBooleanVerifier_acceptanceProb_eq]
  exact one_le_eventProb_of_forall fun ω => by
    unfold hsFullAccepts fullMIPAccepts
    by_cases hoff : ω.OffGrid S
    · refine Or.inr ⟨hoff, ?_⟩
      let ω' := fullMIPRandOffGridEquiv S ⟨ω, hoff⟩
      have hV := mipVariety_degreeLE (inst φ) S E jSel ω'
      change mipAccepts (inst φ) S E jSel
        (decodeBoundedHSProvers fieldBits S d a hbits strat).pointOracle
        (decodeBoundedHSProvers fieldBits S d a hbits strat).planesOracle
        (decodeBoundedHSProvers fieldBits S d a hbits strat).varietiesOracle ω'
      dsimp only [strat]
      rw [decodeBoundedHSProvers_encodeHonest_pointOracle,
        decodeBoundedHSProvers_encodeHonest_planesOracle]
      unfold mipAccepts
      rw [
        decodeBoundedHSProvers_encodeHonest_varietiesOracle fieldBits S d r a hbits
          f fp fv hfp hfv (mipVariety (inst φ) S E jSel ω') hV]
      exact hacc ω'
    · exact Or.inl hoff

/-- Claim 12's full-field soundness bound for every Boolean prover strategy.  The degree
hypotheses are discharged by the bounded answer decoder rather than assumed of the strategy. -/
theorem hsBooleanVerifier_soundness :
    ∃ c₀ c₁ : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (m k s t r d : ℕ) (_ : NeZero t) (fBits : ℕ)
      (fieldBits : (Fin fBits → Bool) ≃ F) (Stmt : Type)
      (inst : Stmt → GapPCSInstance F m k s t) (S : Finset F)
      (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (a : ℕ)
      (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
      (φ : Stmt) (strat : MIPVerifier.Provers 3 (HSBoundedQuestion F m r S.card) a)
      (ε δ : ℝ),
      0 < δ → δ ≤ 1 → 0 ≤ ε → 0 < r → 0 < d →
      (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card F : ℝ) →
      (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card F : ℝ) →
      ((degreeLEPolynomialFinset F m d).card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
            (Real.log ((δ / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1 →
      16 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ ^ 2 →
      S.card < Fintype.card F → (inst φ).IsNo d ε →
      (hsBooleanVerifier fBits fieldBits inst S E jSel d a hbits).acceptanceProb φ strat ≤
        δ + 4 * ε / δ + 4 * ((r * S.card * d : ℕ) : ℝ) /
            (δ * ((Fintype.card F : ℝ) - (S.card : ℝ))) +
          (r : ℝ) * (S.card : ℝ) / (Fintype.card F : ℝ) := by
  obtain ⟨c₀, c₁, hsound⟩ := claim12_full_soundness
  refine ⟨c₀, c₁, ?_⟩
  intro F _ _ _ m k s t r d _ fBits fieldBits Stmt inst S E jSel a hbits φ strat ε δ
    hδ hδ1 hε hr hd hfieldSize hmean hunion hjohnson hS hno
  rw [hsBooleanVerifier_acceptanceProb_eq]
  have hdeg := decodeBoundedHSProvers_degreeLE fieldBits S d r a hbits strat
  exact hsound F m k s t r d ‹NeZero t› (inst φ) S E jSel ε δ hδ hδ1 hε hr hd
    hfieldSize hmean hunion hjohnson hS hno _ _ _ hdeg.1 hdeg.2

theorem hsAcceptanceProb_ofOracles (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (f : (Fin m → F) → F)
    (fp : PlanesOracle F m) (fv : Variety F r m → MvPolynomial (Fin r) F) :
    hsAcceptanceProb I S E jSel (HSProvers.ofOracles f fp fv)
      = eventProb (mipAccepts I S E jSel f fp fv) := rfl

/-! ## From the exact Boolean sampler back to the on-grid sampler -/

/-- The exact Boolean tape samples all of `𝔽^m`, so it must also cover the exceptional on-grid
case that the semantic sampler conditions away. That case costs at most
`r|S|/q`, which is exactly the fourth summand of Claim 12's full-sampler bound. -/
theorem hsFullAcceptanceProb_le (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (Prov : HSProvers F m r) :
    hsFullAcceptanceProb I S E jSel Prov ≤
      hsAcceptanceProb I S E jSel Prov +
        (r : ℝ) * (S.card : ℝ) / (Fintype.card F : ℝ) :=
  eventProb_fullMIPAccepts_le I S E jSel Prov.pointOracle Prov.planesOracle Prov.varietiesOracle

/-! ## Bundling one verifier per statement into a single dependent question space

§3.4 builds its verifier from a *fixed* 3SAT formula, so the question space depends
on the statement; Definition 3 asks instead for one verifier per input *length*.  The dependent
sum `Σ φ, Q φ` reconciles the two: the bundled verifier tags each query with the statement it
came from, which changes nothing since the statement is common knowledge. -/

/-- Pack a family of verifiers — one per statement, each with its own finite question space —
into a single verifier over the dependent sum of those question spaces. -/
def sigmaBundle {Stmt : Type*} {Q : Stmt → Type*} {p ra aa : ℕ}
    [∀ φ, Fintype (Q φ)] [Fintype (Σ φ : Stmt, Q φ)]
    (V : ∀ φ : Stmt, MIPVerifier p Stmt (Q φ) ra aa) :
    MIPVerifier p Stmt (Σ φ : Stmt, Q φ) ra aa where
  query := fun φ R i => ⟨φ, (V φ).query φ R i⟩
  accept := fun φ R answers => (V φ).accept φ R answers

/-- A bundled strategy is read by the local verifier at the statement's own fibre. -/
theorem sigmaBundle_acceptanceProb {Stmt : Type*} {Q : Stmt → Type*} {p ra aa : ℕ}
    [∀ φ, Fintype (Q φ)] [Fintype (Σ φ : Stmt, Q φ)]
    (V : ∀ φ : Stmt, MIPVerifier p Stmt (Q φ) ra aa) (φ : Stmt)
    (strat : MIPVerifier.Provers p (Σ φ : Stmt, Q φ) aa) :
    (sigmaBundle V).acceptanceProb φ strat =
      (V φ).acceptanceProb φ (fun i q => strat i ⟨φ, q⟩) := rfl

/-- Bundling preserves completeness: the provers answer each fibre with that statement's own
witness strategy, which is legitimate because the provers see the statement. -/
theorem sigmaBundle_completenessAtLeast {Stmt : Type*} {Q : Stmt → Type*} {p ra aa : ℕ}
    [∀ φ, Fintype (Q φ)] [Fintype (Σ φ : Stmt, Q φ)]
    (V : ∀ φ : Stmt, MIPVerifier p Stmt (Q φ) ra aa) {c : ℝ} {L : Stmt → Prop}
    (h : ∀ φ : Stmt, L φ →
      ∃ st : MIPVerifier.Provers p (Q φ) aa, c ≤ (V φ).acceptanceProb φ st) :
    (sigmaBundle V).CompletenessAtLeast c L := by
  classical
  intro φ hφ
  refine ⟨fun i q => if hq : L q.1 then (h q.1 hq).choose i q.2 else fun _ => false, ?_⟩
  rw [sigmaBundle_acceptanceProb]
  simp only [dite_eq_left hφ]
  exact (h φ hφ).choose_spec

/-- Bundling preserves soundness: a bundled strategy restricts to a local one on each fibre. -/
theorem sigmaBundle_soundnessBelow {Stmt : Type*} {Q : Stmt → Type*} {p ra aa : ℕ}
    [∀ φ, Fintype (Q φ)] [Fintype (Σ φ : Stmt, Q φ)]
    (V : ∀ φ : Stmt, MIPVerifier p Stmt (Q φ) ra aa) {s' : ℝ} {L : Stmt → Prop}
    (h : ∀ φ : Stmt, ¬ L φ → ∀ st : MIPVerifier.Provers p (Q φ) aa,
      (V φ).acceptanceProb φ st < s') :
    (sigmaBundle V).SoundnessBelow s' L := by
  intro φ hφ strat
  rw [sigmaBundle_acceptanceProb]
  exact h φ hφ _

/-! ## Lemma 4, explicit-parameter form: completeness -/

/-- **Lemma 4, completeness half** (bundled).  On a YES instance the prescribed
oracles, bundled into a single three-prover strategy profile, are accepted with probability `1`
and satisfy the degree bounds Claim 12 assumes. -/
theorem lemma4_explicit_completeness (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t) (hr : 0 < r)
    (hS : S.card < Fintype.card F) (hyes : I.IsYes d) :
    ∃ Prov : HSProvers F m r, HSProversDegreeLE S d r Prov ∧
      1 ≤ hsAcceptanceProb I S E jSel Prov := by
  obtain ⟨f, fp, fv, hfp, hfv, hacc⟩ := mipAccepts_of_isYes I S E jSel hr hyes
  let : Nonempty { z : Fin r → F // ∀ i, z i ∉ S } := offGrid_nonempty S hS
  let : Nonempty (MIPRand F m r S) := inferInstance
  refine ⟨HSProvers.ofOracles f fp fv, ⟨?_, ?_⟩, ?_⟩
  · simpa using hfp
  · simpa using hfv
  · rw [hsAcceptanceProb_ofOracles]
    exact one_le_eventProb_of_forall hacc

/-! ## Lemma 4, explicit-parameter form: soundness -/

/-- **Lemma 4, soundness half** (bundled): Claim 12 transported across the
bundling.  Every three-prover strategy profile obeying the degree bounds is accepted on a NO
instance with probability at most `δ + 4ε/δ + 4r|S|d/(δ(q − |S|))`. -/
theorem lemma4_explicit_soundness :
    ∃ c₀ c₁ : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m k s t r d : ℕ)
      (_ : NeZero t) (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
      (jSel : UniformConstraintSelector F m t) (ε δ : ℝ),
      0 < δ → δ ≤ 1 → 0 ≤ ε → 0 < r → 0 < d →
      (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card F : ℝ) →
      (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card F : ℝ) →
      ((degreeLEPolynomialFinset F m d).card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
            (Real.log ((δ / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1 →
      16 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ ^ 2 →
      S.card < Fintype.card F →
      I.IsNo d ε →
      ∀ Prov : HSProvers F m r, HSProversDegreeLE S d r Prov →
        hsAcceptanceProb I S E jSel Prov ≤
          δ + 4 * ε / δ + 4 * ((r * S.card * d : ℕ) : ℝ)
            / (δ * ((Fintype.card F : ℝ) - (S.card : ℝ))) := by
  obtain ⟨c₀, c₁, hclaim12⟩ := claim12_soundness
  refine ⟨c₀, c₁, ?_⟩
  intro F _ _ _ m k s t r d _ I S E jSel ε δ hδ hδ1 hε hr hd hfield hmean hunion
    hjohnson hS hno Prov hdeg
  exact hclaim12 F m k s t r d ‹NeZero t› I S E jSel ε δ hδ hδ1 hε hr hd hfield hmean hunion
    hjohnson hS hno Prov.pointOracle Prov.planesOracle Prov.varietiesOracle hdeg.1 hdeg.2

/-! ## Lemma 4, explicit-parameter form -/

/-- **Lemma 4, explicit-parameter form** (proof of Lemma 4).  Every quantity is an explicit
parameter carrying the paper's own hypotheses; no `O`/`o` appears.  For a `GapPCS` instance and
the three-prover MIP verifier of §3.4, the verifier has completeness `1` on YES
instances and soundness at most `δ + 4ε/δ + 4r|S|d/(δ(q − |S|))` on NO instances — the two halves
being `PCP.HarshaSudan.mipAccepts_of_isYes` and `PCP.HarshaSudan.claim12_soundness`, transported
across the bundling of the three oracles into one three-prover strategy profile.

The hypotheses include Theorem 11's degree positivity, field-size, plane-mean, and
random-extension union budgets, plus the corrected list-size condition `16(d/q) ≤ δ²`
(erratum A10 of `PCP.HarshaSudan.MIPVerifier`). -/
theorem lemma4_explicit :
    ∃ c₀ c₁ : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m k s t r d : ℕ)
      (_ : NeZero t) (I : GapPCSInstance F m k s t) (S : Finset F) (E : Fin k ↪ (Fin r → S))
      (jSel : UniformConstraintSelector F m t) (ε δ : ℝ),
      0 < δ → δ ≤ 1 → 0 ≤ ε → 0 < r → 0 < d →
      (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card F : ℝ) →
      (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card F : ℝ) →
      ((degreeLEPolynomialFinset F m d).card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card F : ℝ) ^ m) *
            (Real.log ((δ / 2) * (Fintype.card F : ℝ) / 2) - 1)) < 1 →
      16 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ ^ 2 →
      S.card < Fintype.card F →
      (I.IsYes d →
        ∃ Prov : HSProvers F m r, HSProversDegreeLE S d r Prov ∧
          1 ≤ hsAcceptanceProb I S E jSel Prov) ∧
      (I.IsNo d ε →
        ∀ Prov : HSProvers F m r, HSProversDegreeLE S d r Prov →
          hsAcceptanceProb I S E jSel Prov ≤
            δ + 4 * ε / δ + 4 * ((r * S.card * d : ℕ) : ℝ)
              / (δ * ((Fintype.card F : ℝ) - (S.card : ℝ)))) := by
  obtain ⟨c₀, c₁, hsound⟩ := lemma4_explicit_soundness
  refine ⟨c₀, c₁, ?_⟩
  intro F _ _ _ m k s t r d _ I S E jSel ε δ hδ hδ1 hε hr hd hfield hmean hunion
    hjohnson hS
  refine ⟨fun hyes => lemma4_explicit_completeness I S E jSel hr hS hyes, fun hno Prov hdeg => ?_⟩
  exact hsound F m k s t r d ‹NeZero t› I S E jSel ε δ hδ hδ1 hε hr hd hfield hmean hunion
    hjohnson hS hno Prov hdeg

/-- **Lemma 4 composed with the corrected explicit Lemma 10.**  The direct APPrime-to-GapPCS
reduction produces ambient dimension `mm+3` and `|F|^(mm+2)` constraints.  The canonical
constant-fibre selector drops the remaining coordinate of the verifier's sampled vector, so the
reduction and Claim 12 compose without the paper's false APPrime-to-AP step or an impossible
ambient-space bijection. -/
theorem lemma4_explicit_sat :
    ∃ (c₀ c₁ : ℕ),
      ∀ n : ℕ, 2 ≤ n → ∀ phi : PCP.SizedThreeSAT n,
        ∀ (mm k : ℕ) (_ : NeZero mm) (_ : NeZero k) (_ : NeZero (mm * k))
          (hcapacity : 40 * n ≤ 2 ^ (mm * k)),
            ∀ p : Polynomial (ZMod 2), p.Monic → Irreducible p →
              p.natDegree = k → 5 * (mm * k) < orderOf (AdjoinRoot.root p) →
              ∀ (H : Type) [Field H] [Fintype H] [DecidableEq H],
                ∀ iotaRoot : AdjoinRoot p →+* H,
                  ∀ CA : ColorArithmetization booleanRuleColorProblem H,
                  ∀ tag : Fin 4 → H, Function.Injective tag →
                    let T := frontierThreeSATColorTable phi (mm * k) hcapacity
                    let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T p H iotaRoot CA
                    (PCP.sizedThreeSATSatisfiable phi ↔
                          (colorAPPrimeInstance TH tag CA
                            (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))).Accepts) ∧
                        ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
                          ∀ iota : H →+* F, ∀ fs : Fin (mm + 4) → F,
                            ∀ pointIndex : (Fin (mm + 2) → F) ≃
                                Fin (Fintype.card F ^ (mm + 2)),
                            ∀ enum : Fin (gridOf iota).card ≃ gridOf iota,
                            Function.Injective fs → ∀ (b : ℕ) (epsilon : ℝ),
                              (CA.deg + 5) * (mm + 2) * Fintype.card H < Fintype.card F →
                              apPrimeBundleDegree (colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))) ≤ b →
                              gapPCSQueryCount (mm + 2) (Fintype.card H) ≤ b →
                              apPrimeGapPCSSize iota (colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))) ≤ b →
                              ((apPrimeUniformThreshold (colorAPPrimeInstance TH tag CA
                                  (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k)))
                                (apPrimeBundleDegree (colorAPPrimeInstance TH tag CA
                                  (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k)))) : ℕ) : ℝ) /
                                  (Fintype.card F : ℝ) ≤ epsilon →
                              let I := colorAPPrimeInstance TH tag CA
                                (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))
                              let d := apPrimeBundleDegree I
                              let k := gapPCSQueryCount (mm + 2) (gridOf iota).card
                              let s := apPrimeGapPCSSize iota I
                              let J := apPrimeGapPCSInstance iota I fs pointIndex enum
                              0 < d ∧ d ≤ b ∧ k ≤ b ∧ s ≤ b ∧
                                (PCP.sizedThreeSATSatisfiable phi → J.IsYes d) ∧
                                (¬ PCP.sizedThreeSATSatisfiable phi → J.IsNo d epsilon) ∧
                                ∀ (r : ℕ) (delta : ℝ) (S : Finset F)
                                  (E : Fin k ↪ (Fin r → S))
                                  (jSel : UniformConstraintSelector F (mm + 3)
                                    (Fintype.card F ^ (mm + 2))),
                                  0 < delta → delta ≤ 1 → 0 < r → 0 < d →
                                  (c₀ : ℝ) * d * (((mm + 3 : ℕ) : ℝ) / delta) ^ c₁ ≤
                                    (Fintype.card F : ℝ) →
                                  (4 : ℝ) * (d + 1) ≤
                                    (delta / 2) * (Fintype.card F : ℝ) →
                                  ((degreeLEPolynomialFinset F (mm + 3) d).card : ℝ) *
                                      Real.exp (-((delta / 2) / 2 *
                                        (Fintype.card F : ℝ) ^ (mm + 3)) *
                                        (Real.log ((delta / 2) *
                                          (Fintype.card F : ℝ) / 2) - 1)) < 1 →
                                  16 * ((d : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ 2 →
                                  S.card < Fintype.card F →
                                  (PCP.sizedThreeSATSatisfiable phi →
                                    ∃ Prov : HSProvers F (mm + 3) r,
                                      HSProversDegreeLE S d r Prov ∧
                                      1 ≤ hsAcceptanceProb J S E
                                        jSel Prov) ∧
                                  (¬ PCP.sizedThreeSATSatisfiable phi →
                                    ∀ Prov : HSProvers F (mm + 3) r,
                                      HSProversDegreeLE S d r Prov →
                                      hsAcceptanceProb J S E
                                          jSel Prov ≤
                                        delta + 4 * epsilon / delta +
                                          4 * ((r * S.card * d : ℕ) : ℝ) /
                                            (delta * ((Fintype.card F : ℝ) -
                                              (S.card : ℝ)))) := by
  obtain ⟨c₀, c₁, hmip⟩ := lemma4_explicit
  refine ⟨c₀, c₁, ?_⟩
  intro n hn phi mm k hmm hkk hmk hcapacity p hmonic hirr hpdeg hord H _ _ _ iotaRoot CA tag htag
  let : NeZero mm := hmm
  let : NeZero k := hkk
  let : NeZero (mm * k) := hmk
  have hrest := exists_frontierGapPCS_reduction n hn phi mm k hmm hkk hmk hcapacity
    p hmonic hirr hpdeg hord H iotaRoot CA tag htag
  let T := frontierThreeSATColorTable phi (mm * k) hcapacity
  let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T p H iotaRoot CA
  refine ⟨hrest.1, ?_⟩
  intro F _ _ _ iota fs pointIndex enum hfs b epsilon hq hdb hkb hsb hepsilon
  obtain ⟨hdpos, hd, hk, hs, hyes, hno⟩ :=
    hrest.2 F iota fs pointIndex enum hfs b epsilon hq hdb hkb hsb hepsilon
  let I := colorAPPrimeInstance TH tag CA (iotaRoot (AdjoinRoot.root p)) (5 * (mm * k))
  let d := apPrimeBundleDegree I
  let k := gapPCSQueryCount (mm + 2) (gridOf iota).card
  let s := apPrimeGapPCSSize iota I
  let J := apPrimeGapPCSInstance iota I fs pointIndex enum
  refine ⟨hdpos, hd, hk, hs, hyes, hno, ?_⟩
  intro r delta S E jSel hdelta hdelta1 hr hdpos hfield hmean hunion hjohnson hS
  have hepsilon_nonneg : 0 ≤ epsilon := by
    exact le_trans (by positivity) hepsilon
  have hverifier := hmip F (mm + 3) k s (Fintype.card F ^ (mm + 2)) r d
    inferInstance J S E jSel epsilon delta
    hdelta hdelta1 hepsilon_nonneg hr hdpos hfield hmean hunion hjohnson hS
  exact ⟨fun hphi => hverifier.1 (hyes hphi), fun hnphi => hverifier.2 (hno hnphi)⟩

/-! ## Divisibility-aware routing dimension -/

/-- The exact outer-field growth comparison in the parameter choice of Lemma 4.  If one inner
block contains at least `scale * clog₂ L` bits and the outer extension has enough blocks to cover
`target`, then its binary cardinality dominates `L ^ target`.  This is the common power estimate
behind the paper's choice `q = (log n)^(scale + 9 + c₁)`. -/
theorem routeOuterFieldPowerBound (L scale target e u : ℕ)
    (heScale : scale * Nat.clog 2 L ≤ e) (houterTarget : target ≤ scale * u) :
    L ^ target ≤ 2 ^ (e * u) := by
  have hL : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by norm_num) L
  have hpow : L ^ target ≤ (2 ^ Nat.clog 2 L) ^ target :=
    Nat.pow_le_pow_left hL target
  have hexp : Nat.clog 2 L * target ≤ e * u := by
    calc
      Nat.clog 2 L * target ≤ Nat.clog 2 L * (scale * u) :=
        Nat.mul_le_mul_left _ houterTarget
      _ = (scale * Nat.clog 2 L) * u := by ring
      _ ≤ e * u := Nat.mul_le_mul_right u heScale
  calc
    L ^ target ≤ (2 ^ Nat.clog 2 L) ^ target := hpow
    _ = 2 ^ (Nat.clog 2 L * target) := by rw [pow_mul]
    _ ≤ 2 ^ (e * u) := Nat.pow_le_pow_right (by norm_num) hexp

/-- The matching upper estimate for the inner-field cardinality in Lemma 4.  The additive
rounding bound `e ≤ scale * clog₂ L + 1` costs only the fixed factor `2^(scale+1)`, so the inner
field remains `O(L^scale)`.  Retaining this exponent is what makes the paper's
`b = L^(scale+3)` degree/query/size budget reachable. -/
theorem innerFieldCard_le_of_blockExponent (L scale e : ℕ) (hL : 2 ≤ L)
    (heUpper : e ≤ scale * Nat.clog 2 L + 1) :
    2 ^ e ≤ 2 ^ (scale + 1) * L ^ scale := by
  let t := Nat.clog 2 L
  have ht : 0 < t := Nat.clog_pos (by norm_num) (by omega)
  have hpred : 2 ^ (t - 1) < L :=
    Nat.pow_pred_clog_lt_self 2 (x := L) (by omega)
  have htSplit : t = (t - 1) + 1 := by omega
  have htPow : 2 ^ t ≤ 2 * L := by
    rw [htSplit, pow_add, pow_one]
    omega
  calc
    2 ^ e ≤ 2 ^ (scale * t + 1) := Nat.pow_le_pow_right (by norm_num) heUpper
    _ = 2 * (2 ^ t) ^ scale := by rw [pow_add, pow_one, pow_mul]; ring
    _ ≤ 2 * (2 * L) ^ scale :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left htPow scale)
    _ = 2 ^ (scale + 1) * L ^ scale := by rw [mul_pow, pow_succ']; ring

/-- The APPrime bundle degree fits the paper's `b = L^(scale+3)` budget.  The inputs are
exactly the three estimates retained by `lemma4`: the color constraint degree, the routing block
count, and the inner-field cardinality. -/
theorem routeBundleDegree_le_budget (L scale cpsi psiDeg mm h : ℕ)
    (hlarge : max 12 (2 * (cpsi + 1) * 2 ^ (scale + 1) + 2) ≤ L)
    (hpsi : psiDeg ≤ cpsi) (hmm : mm ≤ L)
    (hh : h ≤ 2 ^ (scale + 1) * L ^ scale) :
    (psiDeg + 1) * (mm + 2) * h + (mm + 3) ≤ L ^ (scale + 3) := by
  have hL4 : 4 ≤ L := (show 4 ≤ 12 by omega).trans
    ((Nat.le_max_left _ _).trans hlarge)
  have hcoef : 2 * (cpsi + 1) * 2 ^ (scale + 1) + 2 ≤ L :=
    (Nat.le_max_right _ _).trans hlarge
  have hpsi' : psiDeg + 1 ≤ cpsi + 1 := by omega
  have hmm2 : mm + 2 ≤ 2 * L := by omega
  have hmm3 : mm + 3 ≤ 2 * L := by omega
  have hmain : (psiDeg + 1) * (mm + 2) * h ≤
      (2 * (cpsi + 1) * 2 ^ (scale + 1)) * L ^ (scale + 1) := by
    calc
      (psiDeg + 1) * (mm + 2) * h ≤
          (cpsi + 1) * (2 * L) * (2 ^ (scale + 1) * L ^ scale) :=
        Nat.mul_le_mul (Nat.mul_le_mul hpsi' hmm2) hh
      _ = (2 * (cpsi + 1) * 2 ^ (scale + 1)) * L ^ (scale + 1) := by
        rw [pow_succ']
        ring
  have htail : mm + 3 ≤ 2 * L ^ (scale + 1) := by
    calc
      mm + 3 ≤ 2 * L := hmm3
      _ ≤ 2 * L ^ (scale + 1) := Nat.mul_le_mul_left 2 (by
        calc
          L = L ^ 1 := by simp
          _ ≤ L ^ (scale + 1) := Nat.pow_le_pow_right (by omega) (by omega))
  calc
    (psiDeg + 1) * (mm + 2) * h + (mm + 3) ≤
        (2 * (cpsi + 1) * 2 ^ (scale + 1) + 2) * L ^ (scale + 1) := by
      nlinarith
    _ ≤ L * L ^ (scale + 1) := Nat.mul_le_mul_right _ hcoef
    _ = L ^ (scale + 2) := by rw [pow_succ']; ring
    _ ≤ L ^ (scale + 3) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The Proposition 30 query count fits the same `L^(scale+3)` budget. -/
theorem routeQueryCount_le_budget (L scale cpsi mm h : ℕ)
    (hlarge : max 12 (2 * (cpsi + 1) * 2 ^ (scale + 1) + 2) ≤ L)
    (hmm : mm ≤ L) (hh : h ≤ 2 ^ (scale + 1) * L ^ scale) :
    gapPCSQueryCount (mm + 2) h ≤ L ^ (scale + 3) := by
  have hL12 : 12 ≤ L := (Nat.le_max_left _ _).trans hlarge
  have hcoef : 2 * 2 ^ (scale + 1) + 2 ≤ L := by
    have hc0 : 2 ≤ 2 * (cpsi + 1) := by omega
    have hc : 2 * 2 ^ (scale + 1) + 2 ≤
        2 * (cpsi + 1) * 2 ^ (scale + 1) + 2 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right (2 ^ (scale + 1)) hc0) 2
    exact hc.trans ((Nat.le_max_right _ _).trans hlarge)
  have hmm2 : mm + 2 ≤ 2 * L := by omega
  have hmm11 : mm + 11 ≤ 2 * L := by omega
  have hmain : (mm + 2) * h ≤
      (2 * 2 ^ (scale + 1)) * L ^ (scale + 1) := by
    calc
      (mm + 2) * h ≤ (2 * L) * (2 ^ (scale + 1) * L ^ scale) :=
        Nat.mul_le_mul hmm2 hh
      _ = (2 * 2 ^ (scale + 1)) * L ^ (scale + 1) := by
        rw [pow_succ']
        ring
  have htail : mm + 11 ≤ 2 * L ^ (scale + 1) := by
    calc
      mm + 11 ≤ 2 * L := hmm11
      _ ≤ 2 * L ^ (scale + 1) := Nat.mul_le_mul_left 2 (by
        calc
          L = L ^ 1 := by simp
          _ ≤ L ^ (scale + 1) := Nat.pow_le_pow_right (by omega) (by omega))
  calc
    gapPCSQueryCount (mm + 2) h = (mm + 2) * h + (mm + 11) := by
      simp [gapPCSQueryCount]
      ring
    _ ≤ (2 * 2 ^ (scale + 1) + 2) * L ^ (scale + 1) := by nlinarith
    _ ≤ L * L ^ (scale + 1) := Nat.mul_le_mul_right _ hcoef
    _ = L ^ (scale + 2) := by rw [pow_succ']; ring
    _ ≤ L ^ (scale + 3) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The Proposition 30 circuit size fits `L^(scale+3)`, including the support-cardinality
and `log q` terms omitted by the paper's shorthand.  The seven-variable support is bounded by its
degree box before the inner-field and outer-bit-degree estimates are inserted. -/
theorem routeCircuitSize_le_budget {F : Type} [CommSemiring F]
    (L scale cpsi psiDeg mm h f u : ℕ) (psiHat : MvPolynomial (Fin 7) F)
    (hscale : 2 ≤ scale)
    (hlarge : max 12 (2 * (((cpsi + 1) ^ 7 *
      (7 * (2 * cpsi + 2) + 4) + 1) + 4 * 2 ^ (scale + 1) +
      5 * ((scale + 1) * u) + 16) + 1) ≤ L)
    (hpsiDeg : psiHat.totalDegree ≤ psiDeg) (hpsi : psiDeg ≤ cpsi)
    (hmm : mm ≤ L) (hh : h ≤ 2 ^ (scale + 1) * L ^ scale)
    (hf : f ≤ (scale + 1) * u * L) :
    gapPCSCircuitSizeBound (mm + 2) h (2 ^ f)
      (psiHat.support.card * (7 * (2 * psiDeg + 2) + 4) + 1) ≤
        L ^ (scale + 3) := by
  let emb : {d // d ∈ psiHat.support} ↪ (Fin 7 → Fin (psiDeg + 1)) :=
    ⟨fun d i => ⟨d.1 i, by
        have hdi : d.1 i ≤ psiHat.totalDegree :=
          (MvPolynomial.monomial_le_degreeOf i d.2).trans
            (MvPolynomial.degreeOf_le_totalDegree psiHat i)
        omega⟩,
      by
        intro a b hab
        apply Subtype.ext
        ext i
        exact congrArg (fun z => (z i).val) hab⟩
  have hsupp : psiHat.support.card ≤ (psiDeg + 1) ^ 7 := by
    calc
      psiHat.support.card = Fintype.card {d // d ∈ psiHat.support} := by simp
      _ ≤ Fintype.card (Fin 7 → Fin (psiDeg + 1)) :=
        Fintype.card_le_of_injective emb emb.injective
      _ = (psiDeg + 1) ^ 7 := by simp
  have hsuppC : psiHat.support.card ≤ (cpsi + 1) ^ 7 := by
    exact hsupp.trans (Nat.pow_le_pow_left (by omega) 7)
  have hfactor : 7 * (2 * psiDeg + 2) + 4 ≤ 7 * (2 * cpsi + 2) + 4 := by
    omega
  have hspsi : psiHat.support.card * (7 * (2 * psiDeg + 2) + 4) + 1 ≤
      (cpsi + 1) ^ 7 * (7 * (2 * cpsi + 2) + 4) + 1 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul hsuppC hfactor) 1
  have hlog : Nat.log 2 (2 ^ f - 1) ≤ f := by
    calc
      Nat.log 2 (2 ^ f - 1) ≤ Nat.log 2 (2 ^ f) :=
        Nat.log_mono_right (Nat.sub_le _ _)
      _ = f := Nat.log_pow (by norm_num) f
  let supportBound :=
    (cpsi + 1) ^ 7 * (7 * (2 * cpsi + 2) + 4) + 1
  let coeff :=
    supportBound + 4 * 2 ^ (scale + 1) + 5 * ((scale + 1) * u) + 16
  have hL12 : 12 ≤ L := (Nat.le_max_left _ _).trans hlarge
  have hcoeff : 2 * coeff + 1 ≤ L := by
    exact (Nat.le_max_right _ _).trans hlarge
  have honepow : 1 ≤ L ^ scale := by
    exact Nat.one_le_pow scale L (by omega)
  have hLpow : L ≤ L ^ scale := by
    calc
      L = L ^ 1 := by simp
      _ ≤ L ^ scale := Nat.pow_le_pow_right (by omega) (by omega)
  have hsupportLift : supportBound ≤ supportBound * L ^ scale := by
    simpa using Nat.mul_le_mul_left supportBound honepow
  have hinnerLift :
      4 * (2 ^ (scale + 1) * L ^ scale) =
        (4 * 2 ^ (scale + 1)) * L ^ scale := by
    ring
  have houterLift :
      5 * ((scale + 1) * u * L) ≤
        (5 * ((scale + 1) * u)) * L ^ scale := by
    simpa [Nat.mul_assoc] using
      Nat.mul_le_mul_left (5 * ((scale + 1) * u)) hLpow
  have hconstantLift : 16 ≤ 16 * L ^ scale := by
    simpa using Nat.mul_le_mul_left 16 honepow
  have hbracket :
      psiHat.support.card * (7 * (2 * psiDeg + 2) + 4) + 1 +
          4 * h + 5 * Nat.log 2 (2 ^ f - 1) + 16 ≤
        coeff * L ^ scale := by
    calc
      psiHat.support.card * (7 * (2 * psiDeg + 2) + 4) + 1 +
          4 * h + 5 * Nat.log 2 (2 ^ f - 1) + 16 ≤
          supportBound + 4 * (2 ^ (scale + 1) * L ^ scale) +
            5 * ((scale + 1) * u * L) + 16 := by omega
      _ ≤ supportBound * L ^ scale +
          (4 * 2 ^ (scale + 1)) * L ^ scale +
          (5 * ((scale + 1) * u)) * L ^ scale +
          16 * L ^ scale := by omega
      _ = coeff * L ^ scale := by
        dsimp [coeff]
        ring
  have hmm4 : mm + 4 ≤ 2 * L := by omega
  have hfive : 5 ≤ L ^ (scale + 1) := by
    calc
      5 ≤ L := by omega
      _ = L ^ 1 := by simp
      _ ≤ L ^ (scale + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    gapPCSCircuitSizeBound (mm + 2) h (2 ^ f)
        (psiHat.support.card * (7 * (2 * psiDeg + 2) + 4) + 1) =
        (mm + 4) *
          (psiHat.support.card * (7 * (2 * psiDeg + 2) + 4) + 1 +
            4 * h + 5 * Nat.log 2 (2 ^ f - 1) + 16) + 5 := by
      simp [gapPCSCircuitSizeBound]
    _ ≤ (2 * L) * (coeff * L ^ scale) + 5 := by gcongr
    _ ≤ (2 * coeff + 1) * L ^ (scale + 1) := by
      rw [pow_succ']
      nlinarith
    _ ≤ L * L ^ (scale + 1) := Nat.mul_le_mul_right _ hcoeff
    _ = L ^ (scale + 2) := by rw [pow_succ']; ring
    _ ≤ L ^ (scale + 3) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The literal seven-variable ψ tree uses the full degree-box circuit budget. -/
theorem routeLiteralCircuitSize_le_budget
    (L scale cpsi mm h f u : ℕ)
    (hscale : 2 ≤ scale)
    (hlarge : max 12 (2 * (((cpsi + 1) ^ 7 *
      (7 * (2 * cpsi + 2) + 4) + 1) + 4 * 2 ^ (scale + 1) +
      5 * ((scale + 1) * u) + 16) + 1) ≤ L)
    (hmm : mm ≤ L) (hh : h ≤ 2 ^ (scale + 1) * L ^ scale)
    (hf : f ≤ (scale + 1) * u * L) :
    gapPCSCircuitSizeBound (mm + 2) h (2 ^ f)
      ((cpsi + 1) ^ 7 * (7 * (2 * cpsi + 2) + 4) + 1) ≤
        L ^ (scale + 3) := by
  let supportBound :=
    (cpsi + 1) ^ 7 * (7 * (2 * cpsi + 2) + 4) + 1
  let coeff :=
    supportBound + 4 * 2 ^ (scale + 1) + 5 * ((scale + 1) * u) + 16
  have hlog : Nat.log 2 (2 ^ f - 1) ≤ f := by
    calc
      Nat.log 2 (2 ^ f - 1) ≤ Nat.log 2 (2 ^ f) :=
        Nat.log_mono_right (Nat.sub_le _ _)
      _ = f := Nat.log_pow (by norm_num) f
  have hL12 : 12 ≤ L := (Nat.le_max_left _ _).trans hlarge
  have hcoeff : 2 * coeff + 1 ≤ L :=
    (Nat.le_max_right _ _).trans hlarge
  have honepow : 1 ≤ L ^ scale :=
    Nat.one_le_pow scale L (by omega)
  have hLpow : L ≤ L ^ scale := by
    calc
      L = L ^ 1 := by simp
      _ ≤ L ^ scale := Nat.pow_le_pow_right (by omega) (by omega)
  have hsupportLift : supportBound ≤ supportBound * L ^ scale := by
    simpa using Nat.mul_le_mul_left supportBound honepow
  have hinnerLift :
      4 * (2 ^ (scale + 1) * L ^ scale) =
        (4 * 2 ^ (scale + 1)) * L ^ scale := by
    ring
  have houterLift :
      5 * ((scale + 1) * u * L) ≤
        (5 * ((scale + 1) * u)) * L ^ scale := by
    simpa [Nat.mul_assoc] using
      Nat.mul_le_mul_left (5 * ((scale + 1) * u)) hLpow
  have hconstantLift : 16 ≤ 16 * L ^ scale := by
    simpa using Nat.mul_le_mul_left 16 honepow
  have hbracket :
      supportBound + 4 * h + 5 * Nat.log 2 (2 ^ f - 1) + 16 ≤
        coeff * L ^ scale := by
    calc
      supportBound + 4 * h + 5 * Nat.log 2 (2 ^ f - 1) + 16 ≤
          supportBound + 4 * (2 ^ (scale + 1) * L ^ scale) +
            5 * ((scale + 1) * u * L) + 16 := by omega
      _ ≤ supportBound * L ^ scale +
          (4 * 2 ^ (scale + 1)) * L ^ scale +
          (5 * ((scale + 1) * u)) * L ^ scale +
          16 * L ^ scale := by omega
      _ = coeff * L ^ scale := by
        dsimp [coeff]
        ring
  have hmm4 : mm + 4 ≤ 2 * L := by omega
  have hfive : 5 ≤ L ^ (scale + 1) := by
    calc
      5 ≤ L := by omega
      _ = L ^ 1 := by simp
      _ ≤ L ^ (scale + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    gapPCSCircuitSizeBound (mm + 2) h (2 ^ f) supportBound =
        (mm + 4) *
          (supportBound + 4 * h + 5 * Nat.log 2 (2 ^ f - 1) + 16) + 5 := by
      simp [gapPCSCircuitSizeBound]
    _ ≤ (2 * L) * (coeff * L ^ scale) + 5 := by gcongr
    _ ≤ (2 * coeff + 1) * L ^ (scale + 1) := by
      rw [pow_succ']
      nlinarith
    _ ≤ L * L ^ (scale + 1) := Nat.mul_le_mul_right _ hcoeff
    _ = L ^ (scale + 2) := by rw [pow_succ']; ring
    _ ≤ L ^ (scale + 3) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The uniform Schwartz--Zippel threshold in the direct APPrime reduction is at most `eta` of
the outer field.  This spends five of the spare outer-field powers after retaining the complete
threshold `max (psiDeg * D) (D + |H|)`. -/
theorem routeUniformThreshold_ratio_le (L scale cpsi psiDeg D h q c1 : ℕ) (eta : ℝ)
    (heta : 0 < eta) (hetaScale : 1 / eta ≤ (scale : ℝ))
    (hL2 : 2 ≤ L) (hscaleL : scale ≤ L) (hpsi : psiDeg ≤ cpsi)
    (hcpsi : cpsi ≤ L) (hD : D ≤ L ^ (scale + 3)) (hh : h ≤ D)
    (hq : L ^ (scale + 9 + c1) ≤ q) :
    ((max (psiDeg * D) (D + h) : ℕ) : ℝ) / (q : ℝ) ≤ eta := by
  have hfirst : psiDeg * D ≤ L * L ^ (scale + 3) :=
    Nat.mul_le_mul (hpsi.trans hcpsi) hD
  have hsecond : D + h ≤ L * L ^ (scale + 3) := by
    have : D + h ≤ 2 * L ^ (scale + 3) := by omega
    exact this.trans (Nat.mul_le_mul_right _ hL2)
  have hthreshold : max (psiDeg * D) (D + h) ≤ L ^ (scale + 4) := by
    rw [show scale + 4 = (scale + 3) + 1 by omega, pow_succ']
    exact max_le hfirst hsecond
  have hLpow : L ≤ L ^ (5 + c1) := by
    calc
      L = L ^ 1 := by simp
      _ ≤ L ^ (5 + c1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hinvPower : 1 / eta ≤ ((L ^ (5 + c1) : ℕ) : ℝ) := by
    calc
      1 / eta ≤ (scale : ℝ) := hetaScale
      _ ≤ (L : ℝ) := by exact_mod_cast hscaleL
      _ ≤ ((L ^ (5 + c1) : ℕ) : ℝ) := by exact_mod_cast hLpow
  have hetaPower : 1 ≤ eta * ((L ^ (5 + c1) : ℕ) : ℝ) := by
    have h := (div_le_iff₀ heta).mp hinvPower
    nlinarith
  have hpowSplit :
      L ^ (scale + 9 + c1) = L ^ (scale + 4) * L ^ (5 + c1) := by
    rw [show scale + 9 + c1 = (scale + 4) + (5 + c1) by omega, pow_add]
  have hmiddle : ((L ^ (scale + 4) : ℕ) : ℝ) ≤
      eta * ((L ^ (scale + 9 + c1) : ℕ) : ℝ) := by
    have hnonneg : 0 ≤ ((L ^ (scale + 4) : ℕ) : ℝ) := by positivity
    calc
      ((L ^ (scale + 4) : ℕ) : ℝ) =
          ((L ^ (scale + 4) : ℕ) : ℝ) * 1 := by ring
      _ ≤ ((L ^ (scale + 4) : ℕ) : ℝ) *
          (eta * ((L ^ (5 + c1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hetaPower hnonneg
      _ = eta * (((L ^ (scale + 9 + c1) : ℕ) : ℝ)) := by
        rw [hpowSplit, Nat.cast_mul]
        ring
  have hqposNat : 0 < q := lt_of_lt_of_le (pow_pos (by omega) _) hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hqposNat
  apply (div_le_iff₀ hqpos).2
  calc
    ((max (psiDeg * D) (D + h) : ℕ) : ℝ) ≤
        ((L ^ (scale + 4) : ℕ) : ℝ) := by exact_mod_cast hthreshold
    _ ≤ eta * ((L ^ (scale + 9 + c1) : ℕ) : ℝ) := hmiddle
    _ ≤ eta * (q : ℝ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (le_of_lt heta)

/-- The strict field-size input of the direct APPrime reduction follows from the bundle budget
and the six-power gap in the paper's outer-field schedule. -/
theorem routeFieldGap_of_bundleBound (L scale psiDeg mm h q c1 : ℕ) (hL : 2 ≤ L)
    (hbundle : (psiDeg + 1) * (mm + 2) * h + (mm + 3) ≤ L ^ (scale + 3))
    (hq : L ^ (scale + 9 + c1) ≤ q) :
    (psiDeg + 1) * (mm + 2) * h < q := by
  calc
    (psiDeg + 1) * (mm + 2) * h <
        (psiDeg + 1) * (mm + 2) * h + (mm + 3) := by omega
    _ ≤ L ^ (scale + 3) := hbundle
    _ < L ^ (scale + 9 + c1) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ ≤ q := hq

/-- The paper's `r`-dimensional interpolation grid at the rounded Lemma 4 schedule.  A grid of
cardinality `L³` contains every `k ≤ L^(scale+3)` constraint tuple once `scale ≥ 2`, while the
outer-field exponent leaves it strictly smaller than the field. -/
theorem exists_routeGrid (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (L scale k c₁ : ℕ) (hL : 2 ≤ L) (hscale : 2 ≤ scale)
    (hk : k ≤ L ^ (scale + 3))
    (hfield : L ^ (scale + 9 + c₁) ≤ Fintype.card F) :
    ∃ (S : Finset F) (_E : Fin k ↪ (Fin scale → S)),
      S.card = L ^ 3 ∧ S.card < Fintype.card F := by
  have hgridField : L ^ 3 < Fintype.card F := by
    apply lt_of_lt_of_le _ hfield
    exact Nat.pow_lt_pow_right hL (by omega)
  have hgridLe : L ^ 3 ≤ Fintype.card F := Nat.le_of_lt hgridField
  obtain ⟨fieldEmbedding⟩ : Nonempty (Fin (L ^ 3) ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hgridLe)
  let S : Finset F := Finset.univ.map fieldEmbedding
  have hScard : S.card = L ^ 3 := by
    simp [S]
  have hkGrid : k ≤ S.card ^ scale := by
    rw [hScard]
    calc
      k ≤ L ^ (scale + 3) := hk
      _ ≤ L ^ (3 * scale) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (L ^ 3) ^ scale := by rw [pow_mul]
  let E : Fin k ↪ (Fin scale → S) :=
    PCP.gridEmbeddingOfCardLe S scale k hkGrid
  exact ⟨S, E, hScard, by simpa [hScard] using hgridField⟩

/-- The two elementary field-size consequences used by Claim 12.  Once the fixed coefficient
`16 / δ²` fits below `L`, the six-power gap between the reduction degree budget and the outer
field simultaneously supplies the mean-size and Johnson inequalities. -/
theorem routeMeanAndJohnson_of_powerGap (L scale c₁ d q : ℕ) (δ : ℝ)
    (hL : 2 ≤ L) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 0 < d)
    (hdBudget : d ≤ L ^ (scale + 3))
    (hq : L ^ (scale + 9 + c₁) ≤ q)
    (hcoeff : 16 / δ ^ 2 ≤ (L : ℝ)) :
    (4 : ℝ) * (d + 1) ≤ δ / 2 * q ∧
      16 * ((d : ℝ) / q) ≤ δ ^ 2 := by
  have hpowNat : L * d ≤ q := by
    calc
      L * d ≤ L * L ^ (scale + 3) :=
        Nat.mul_le_mul_left L hdBudget
      _ = L ^ (scale + 4) := by
        simpa [Nat.mul_comm, show scale + 4 = (scale + 3) + 1 by omega] using
          (pow_succ L (scale + 3)).symm
      _ ≤ L ^ (scale + 9 + c₁) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ q := hq
  have hpow : (L : ℝ) * d ≤ q := by
    exact_mod_cast hpowNat
  have hqpos : (0 : ℝ) < q := by
    have : 0 < L ^ (scale + 9 + c₁) := by positivity
    exact_mod_cast this.trans_le hq
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have h16L : (16 : ℝ) ≤ δ ^ 2 * L := by
    have h := (div_le_iff₀ hδsq).mp hcoeff
    nlinarith
  have h16δL : (16 : ℝ) ≤ δ * L := by
    have hδsq_le_delta : δ ^ 2 ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hδsq_le_delta
      (by positivity : (0 : ℝ) ≤ L)]
  constructor
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h16d : (16 : ℝ) * d ≤ δ * q := by
      nlinarith [mul_le_mul_of_nonneg_right h16δL
          (by positivity : (0 : ℝ) ≤ d),
        mul_le_mul_of_nonneg_left hpow hδ.le]
    nlinarith
  · rw [show 16 * ((d : ℝ) / q) = (16 * d) / q by ring,
      div_le_iff₀ hqpos]
    nlinarith [mul_le_mul_of_nonneg_right h16L
        (by positivity : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_left hpow hδsq.le]

/-- Theorem 11's field-size hypothesis at the Lemma 4 power schedule.  The factor
`((m+3)/δ)^c₁` is kept intact until `m+3 ≤ 2L`; the remaining fixed coefficient is absorbed by
one of the six spare powers of `L` in the outer field. -/
theorem routeTheorem11Field_of_powerGap (L scale c₀ c₁ d m q : ℕ) (δ : ℝ)
    (hL : 2 ≤ L) (hδ : 0 < δ)
    (hd : d ≤ L ^ (scale + 3)) (hm : m ≤ 2 * L)
    (hq : L ^ (scale + 9 + c₁) ≤ q)
    (hcoeff : (c₀ : ℝ) * (2 / δ) ^ c₁ ≤ L) :
    (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ q := by
  have hmR : (m : ℝ) ≤ 2 * L := by exact_mod_cast hm
  have hratio : (m : ℝ) / δ ≤ (2 * L) / δ :=
    (div_le_div_iff_of_pos_right hδ).mpr hmR
  have hratio0 : 0 ≤ (m : ℝ) / δ := by positivity
  have hpowRatio : ((m : ℝ) / δ) ^ c₁ ≤ ((2 * L : ℝ) / δ) ^ c₁ :=
    pow_le_pow_left₀ hratio0 hratio c₁
  have hdR : (d : ℝ) ≤ L ^ (scale + 3) := by exact_mod_cast hd
  have hmain :
      (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤
        L * L ^ (scale + 3) * L ^ c₁ := by
    calc
      (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤
          (c₀ : ℝ) * L ^ (scale + 3) * ((2 * L : ℝ) / δ) ^ c₁ := by
            gcongr
      _ = ((c₀ : ℝ) * (2 / δ) ^ c₁) * L ^ (scale + 3) * L ^ c₁ := by
            rw [show (2 * (L : ℝ)) / δ = (2 / δ) * L by ring, mul_pow]
            ring
      _ ≤ L * L ^ (scale + 3) * L ^ c₁ := by
            gcongr
  have hpowerNat :
      L * L ^ (scale + 3) * L ^ c₁ ≤ L ^ (scale + 9 + c₁) := by
    calc
      L * L ^ (scale + 3) * L ^ c₁ = L ^ (scale + 4) * L ^ c₁ := by
        congr 1
        simpa [Nat.mul_comm, show scale + 4 = (scale + 3) + 1 by omega] using
          (pow_succ L (scale + 3)).symm
      _ = L ^ (scale + 4 + c₁) := (pow_add L (scale + 4) c₁).symm
      _ ≤ L ^ (scale + 9 + c₁) :=
        Nat.pow_le_pow_right (by omega) (by omega)
  have hpower :
      (L : ℝ) * L ^ (scale + 3) * L ^ c₁ ≤ L ^ (scale + 9 + c₁) := by
    exact_mod_cast hpowerNat
  exact hmain.trans (hpower.trans (by exact_mod_cast hq))

/-- The polynomial-carrier concentration input of Claim 12 at the Lemma 4 power schedule.
The carrier remains intact: its coefficient-box cardinality bound and the two scalar tail
premises are fed directly to `polynomialCarrier_mul_qaryTail_lt_one`. -/
theorem routePolynomialCarrierConcentration_of_powerGap
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (L scale c₁ d m : ℕ) (δ : ℝ)
    (hL : 2 ≤ L) (hδ : 0 < δ) (hm : 0 < m)
    (hd : d ≤ L ^ (scale + 3))
    (hq : L ^ (scale + 9 + c₁) ≤ Fintype.card F)
    (hlogCoeff : 16 * Real.exp 2 / δ ^ 2 ≤ (L : ℝ))
    (hboxCoeff : 8 / δ ≤ (L : ℝ)) :
    ((degreeLEPolynomialFinset F m d).card : ℝ) *
        Real.exp (
          -((δ / 2) / 2 *
            (Fintype.card F : ℝ) ^ m) *
          (Real.log ((δ / 2) *
            (Fintype.card F : ℝ) / 2) - 1)) < 1 := by
  let q : ℝ := Fintype.card F
  have hqNat : 1 < Fintype.card F := by
    calc
      1 < L ^ (scale + 9 + c₁) :=
        Nat.one_lt_pow (by omega) (by omega)
      _ ≤ Fintype.card F := hq
  have hqReal : 1 < q := by
    dsimp [q]
    exact_mod_cast hqNat
  have hqBase : (L : ℝ) ≤ q := by
    have hLpow : L ≤ L ^ (scale + 9 + c₁) := by
      calc
        L = L ^ 1 := by simp
        _ ≤ L ^ (scale + 9 + c₁) :=
          Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [q]
    exact_mod_cast hLpow.trans hq
  have hlogScale : 4 * Real.exp 2 ≤ (δ / 2) ^ 2 * q := by
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hfixed : 16 * Real.exp 2 ≤ (L : ℝ) * δ ^ 2 :=
      (div_le_iff₀ hδsq).mp hlogCoeff
    have hfield : (L : ℝ) * δ ^ 2 ≤ q * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hqBase hδsq.le
    nlinarith
  have hpowerPos : 0 < L ^ (scale + 3) := Nat.pow_pos (by omega)
  have hbase : d + 1 ≤ L ^ (scale + 4) := by
    calc
      d + 1 ≤ L ^ (scale + 3) + 1 := Nat.add_le_add_right hd 1
      _ ≤ 2 * L ^ (scale + 3) := by omega
      _ ≤ L * L ^ (scale + 3) :=
        Nat.mul_le_mul_right (L ^ (scale + 3)) hL
      _ = L ^ (scale + 4) := by
        simpa [Nat.mul_comm, show scale + 4 = (scale + 3) + 1 by omega] using
          (pow_succ L (scale + 3)).symm
  have hLpowm : L ≤ L ^ m := by
    calc
      L = L ^ 1 := by simp
      _ ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm
  have hboxNat : L * (d + 1) ^ m < Fintype.card F ^ m := by
    calc
      L * (d + 1) ^ m ≤ L ^ m * (L ^ (scale + 4)) ^ m :=
        Nat.mul_le_mul hLpowm (Nat.pow_le_pow_left hbase m)
      _ = (L * L ^ (scale + 4)) ^ m := (Nat.mul_pow _ _ _).symm
      _ = (L ^ (scale + 5)) ^ m := by
        congr 1
        simpa [Nat.mul_comm, show scale + 5 = (scale + 4) + 1 by omega] using
          (pow_succ L (scale + 4)).symm
      _ < (L ^ (scale + 9 + c₁)) ^ m := by
        apply Nat.pow_lt_pow_left
        · exact Nat.pow_lt_pow_right (by omega) (by omega)
        · omega
      _ ≤ Fintype.card F ^ m := Nat.pow_le_pow_left hq m
  have hscaled :
      (8 / δ) * (((d + 1) ^ m : ℕ) : ℝ) <
        (Fintype.card F : ℝ) ^ m := by
    calc
      (8 / δ) * (((d + 1) ^ m : ℕ) : ℝ) ≤
          (L : ℝ) * (((d + 1) ^ m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hboxCoeff (by positivity)
      _ < (Fintype.card F : ℝ) ^ m := by exact_mod_cast hboxNat
  have hscaledMul := mul_lt_mul_of_pos_right hscaled hδ
  have hbox :
      (((d + 1) ^ m : ℕ) : ℝ) <
        (δ / 2) * q ^ m / 4 := by
    dsimp [q]
    field_simp [hδ.ne'] at hscaledMul
    nlinarith
  have hcardNat := degreeLEPolynomialFinset_card_le_pow_box F m d
  have hcard :
      ((degreeLEPolynomialFinset F m d).card : ℝ) ≤
        q ^ ((d + 1) ^ m) := by
    dsimp [q]
    exact_mod_cast hcardNat
  simpa only [q] using
    polynomialCarrier_mul_qaryTail_lt_one
      (degreeLEPolynomialFinset F m d).card ((d + 1) ^ m) m
      (δ / 2) q (by positivity) hqReal hcard hlogScale hbox

/-- The final Claim 12 endpoint at the Lemma 4 power schedule.  The grid and degree remain in
the paper's joint numerator until the outer-field gap is spent, after which the three error terms
are each bounded by `μ / 3`. -/
theorem routeSoundnessEndpoint_of_powerGap
    (L scale c₁ d s q : ℕ) (δ η μ : ℝ)
    (hL : 2 ≤ L) (hδ : 0 < δ) (hμ : 0 < μ)
    (hδμ : δ ≤ μ / 3) (hημ : η ≤ δ * μ / 12)
    (hscale : scale ≤ L) (hd : d ≤ L ^ (scale + 3))
    (hs : s = L ^ 3) (hq : L ^ (scale + 9 + c₁) ≤ q)
    (hcoeff : 24 / (δ * μ) ≤ (L : ℝ)) :
    δ + 4 * η / δ +
        4 * ((scale * s * d : ℕ) : ℝ) /
          (δ * ((q : ℝ) - (s : ℝ))) ≤ μ := by
  have hqPosNat : 0 < q := by
    exact lt_of_lt_of_le (Nat.pow_pos (by omega)) hq
  have hgridDouble : 2 * s ≤ q := by
    rw [hs]
    calc
      2 * L ^ 3 ≤ L * L ^ 3 := Nat.mul_le_mul_right (L ^ 3) hL
      _ = L ^ 4 := by norm_num [pow_succ']
      _ ≤ L ^ (scale + 9 + c₁) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ q := hq
  have hgap :
      (q : ℝ) / 2 ≤ (q : ℝ) - (s : ℝ) := by
    have hgridDoubleReal : (2 : ℝ) * s ≤ q := by exact_mod_cast hgridDouble
    linarith
  have hgapPos : 0 < (q : ℝ) - (s : ℝ) := by
    have hqPos : 0 < (q : ℝ) := by exact_mod_cast hqPosNat
    linarith
  have hmonomial : scale * s * d ≤ L ^ (scale + 7) := by
    rw [hs]
    calc
      scale * L ^ 3 * d ≤ L * L ^ 3 * L ^ (scale + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (L ^ 3) hscale) hd
      _ = L ^ 4 * L ^ (scale + 3) := by
        congr 1
        norm_num [pow_succ']
      _ = L ^ (4 + (scale + 3)) := (pow_add L 4 (scale + 3)).symm
      _ = L ^ (scale + 7) := by congr 1; omega
  have hpower : L * L ^ (scale + 7) ≤ q := by
    calc
      L * L ^ (scale + 7) = L ^ (scale + 8) := by
        simpa [Nat.mul_comm, show scale + 8 = (scale + 7) + 1 by omega] using
          (pow_succ L (scale + 7)).symm
      _ ≤ L ^ (scale + 9 + c₁) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ q := hq
  have hscaled :
      (24 / (δ * μ)) * ((scale * s * d : ℕ) : ℝ) ≤ (q : ℝ) := by
    calc
      (24 / (δ * μ)) * ((scale * s * d : ℕ) : ℝ) ≤
          (L : ℝ) * ((scale * s * d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ ≤ (L : ℝ) * (L ^ (scale + 7) : ℕ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmonomial) (by positivity)
      _ ≤ (q : ℝ) := by exact_mod_cast hpower
  have hδμPos : 0 < δ * μ := mul_pos hδ hμ
  have hscaledMul := mul_le_mul_of_nonneg_right hscaled hδμPos.le
  have hnumerator :
      (24 : ℝ) * ((scale * s * d : ℕ) : ℝ) ≤ δ * μ * q := by
    field_simp [hδμPos.ne'] at hscaledMul
    nlinarith
  have hfirst : 4 * η / δ ≤ μ / 3 := by
    apply (div_le_iff₀ hδ).2
    nlinarith
  have hthird :
      4 * ((scale * s * d : ℕ) : ℝ) /
          (δ * ((q : ℝ) - (s : ℝ))) ≤ μ / 3 := by
    have hdenPos : 0 < δ * ((q : ℝ) - (s : ℝ)) :=
      mul_pos hδ hgapPos
    apply (div_le_iff₀ hdenPos).2
    calc
      4 * ((scale * s * d : ℕ) : ℝ) ≤ δ * μ * q / 6 := by
        nlinarith
      _ = (δ * μ / 3) * ((q : ℝ) / 2) := by ring
      _ ≤ (δ * μ / 3) * ((q : ℝ) - (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = μ / 3 * (δ * ((q : ℝ) - (s : ℝ))) := by ring
  linarith

/-- The exceptional on-grid probability introduced by the exact Boolean random tape.  At the
Lemma 4 schedule its intact numerator `scale * |S|` costs only four powers of `L`, so one fixed
coefficient cutoff bounds it by `μ / 4`. -/
theorem routeOffGridError_of_powerGap
    (L scale c₁ s q : ℕ) (μ : ℝ)
    (hL : 2 ≤ L) (hμ : 0 < μ) (hscale : scale ≤ L)
    (hs : s = L ^ 3) (hq : L ^ (scale + 9 + c₁) ≤ q)
    (hcoeff : 4 / μ ≤ (L : ℝ)) :
    (scale : ℝ) * s / q ≤ μ / 4 := by
  have hmonomial : scale * s ≤ L ^ 4 := by
    rw [hs]
    calc
      scale * L ^ 3 ≤ L * L ^ 3 := Nat.mul_le_mul_right (L ^ 3) hscale
      _ = L ^ 4 := by norm_num [pow_succ']
  have hpower : L * L ^ 4 ≤ q := by
    calc
      L * L ^ 4 = L ^ 5 := by norm_num [pow_succ']
      _ ≤ L ^ (scale + 9 + c₁) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ q := hq
  have hscaled : (4 / μ) * ((scale * s : ℕ) : ℝ) ≤ (q : ℝ) := by
    calc
      (4 / μ) * ((scale * s : ℕ) : ℝ) ≤
          (L : ℝ) * ((scale * s : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ ≤ (L : ℝ) * (L ^ 4 : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hmonomial) (by positivity)
      _ ≤ (q : ℝ) := by exact_mod_cast hpower
  have hqPosNat : 0 < q :=
    lt_of_lt_of_le (Nat.pow_pos (by omega)) hq
  have hqPos : 0 < (q : ℝ) := by exact_mod_cast hqPosNat
  apply (div_le_iff₀ hqPos).2
  have hscaledMul := mul_le_mul_of_nonneg_right hscaled hμ.le
  field_simp [hμ.ne'] at hscaledMul
  have hcast : (((scale * s : ℕ) : ℝ)) = (scale : ℝ) * s := by norm_num
  rw [hcast] at hscaledMul
  nlinarith

/-! ## The exact Boolean tape's bit budget

The complexity paragraph of §3.4 charges the verifier `3m log q` bits for its three `𝔽^m` samples
plus `(2 + r) log q` for the constraint index and the variety's parameters.  With `H` a subfield of
`𝔽` the outer degree `[𝔽 : H]` is an *integer*, and Lemma 26's `q ≥ c·m·h` makes it at least `2`
(`PCP.HarshaSudan.Obstruction.outerDegree_ge_two`); the schedule below realises the extremal case
`[𝔽 : H] = 2`, so the three field samples cost exactly `6·mm·e` bits. See
`PCP/HarshaSudan/ERRATA.md` E163 and `PCP.HarshaSudan.RandomnessObstruction` for why `3 + ε` is not
reachable here. -/

/-- The bit count of the exact Boolean tape, at the quadratic outer extension.  The dominant
term is `6·(mm·e) ≤ 6·(L + mm)`; the residue `2·e·(11 + scale)` is a fixed multiple of
`clog₂ L`. -/
theorem routeRandomBudget_le (L scale mm e : ℕ)
    (hscale : 2 ≤ scale) (hclog : 1 ≤ Nat.clog 2 L)
    (hpad : mm * e < L + mm) (hmmdef : mm = L / (scale * Nat.clog 2 L))
    (heUpper : e ≤ scale * Nat.clog 2 L + 1) :
    e * 2 * (3 * (mm + 3) + 2 + scale) ≤
      6 * L + 6 * (L / scale) + 2 * (scale + 1) * (scale + 11) * Nat.clog 2 L := by
  have hmm : mm ≤ L / scale := by
    rw [hmmdef]
    exact Nat.div_le_div_left (Nat.le_mul_of_pos_right scale hclog) (by omega)
  have he : e ≤ (scale + 1) * Nat.clog 2 L := by
    calc
      e ≤ scale * Nat.clog 2 L + 1 := heUpper
      _ ≤ scale * Nat.clog 2 L + Nat.clog 2 L := by omega
      _ = (scale + 1) * Nat.clog 2 L := by ring
  have hme : mm * e ≤ L + mm := by omega
  calc
    e * 2 * (3 * (mm + 3) + 2 + scale)
        = 6 * (mm * e) + 2 * e * (11 + scale) := by ring
    _ ≤ 6 * (L + mm) + 2 * ((scale + 1) * Nat.clog 2 L) * (11 + scale) := by
        gcongr
    _ = 6 * L + 6 * mm + 2 * (scale + 1) * (scale + 11) * Nat.clog 2 L := by ring
    _ ≤ 6 * L + 6 * (L / scale) + 2 * (scale + 1) * (scale + 11) * Nat.clog 2 L := by
        gcongr

/-- The answer alphabet is `poly log n` bits (Lemma 4's `a = poly log n`). At the routing
schedule of `lemma4` the plane box costs `L^{2 scale + 8}` and the variety box
`L^{scale(scale+8)}`, so a single fixed exponent depending only on `scale` bounds the whole
budget. -/
theorem hsAnswerBitBudget_le_pow (L scale f : ℕ) (hL : 3 ≤ L) (hscale : 2 ≤ scale)
    (hscaleL : scale ≤ L) (hf : f ≤ L ^ 3) :
    hsAnswerBitBudget f scale (L ^ (scale + 3)) (L ^ 3) ≤
      L ^ (scale * scale + 8 * scale + 5) := by
  have hLpos : 0 < L := by omega
  have hpow1 : ∀ j : ℕ, 1 ≤ L ^ j := fun j => Nat.one_le_pow j L hLpos
  have h1 : L ^ (scale + 3) + 1 ≤ L ^ (scale + 4) := by
    calc
      L ^ (scale + 3) + 1 ≤ 2 * L ^ (scale + 3) := by have := hpow1 (scale + 3); omega
      _ ≤ L * L ^ (scale + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (scale + 4) := by ring
  have h2 : (L ^ (scale + 3) + 1) ^ 2 ≤ L ^ (2 * scale + 8) := by
    calc
      (L ^ (scale + 3) + 1) ^ 2 ≤ (L ^ (scale + 4)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = L ^ (2 * scale + 8) := by rw [← pow_mul]; ring_nf
  have h3 : scale * L ^ 3 * L ^ (scale + 3) + 1 ≤ L ^ (scale + 8) := by
    have hmul : scale * L ^ 3 * L ^ (scale + 3) ≤ L ^ (scale + 7) := by
      calc
        scale * L ^ 3 * L ^ (scale + 3) ≤ L * L ^ 3 * L ^ (scale + 3) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hscaleL)
        _ = L ^ (scale + 7) := by ring
    calc
      scale * L ^ 3 * L ^ (scale + 3) + 1 ≤ L ^ (scale + 7) + 1 := by omega
      _ ≤ 2 * L ^ (scale + 7) := by have := hpow1 (scale + 7); omega
      _ ≤ L * L ^ (scale + 7) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (scale + 8) := by ring
  have h4 : (scale * L ^ 3 * L ^ (scale + 3) + 1) ^ scale ≤ L ^ (scale * scale + 8 * scale) := by
    calc
      (scale * L ^ 3 * L ^ (scale + 3) + 1) ^ scale ≤ (L ^ (scale + 8)) ^ scale :=
        Nat.pow_le_pow_left h3 scale
      _ = L ^ (scale * scale + 8 * scale) := by rw [← pow_mul]; ring_nf
  have hexp : 2 * scale + 8 ≤ scale * scale + 8 * scale := by nlinarith
  have h5 : 1 + (L ^ (scale + 3) + 1) ^ 2 + (scale * L ^ 3 * L ^ (scale + 3) + 1) ^ scale ≤
      L ^ (scale * scale + 8 * scale + 1) := by
    have hmid : L ^ (2 * scale + 8) ≤ L ^ (scale * scale + 8 * scale) :=
      Nat.pow_le_pow_right hLpos hexp
    have hbig : 3 * L ^ (scale * scale + 8 * scale) ≤ L ^ (scale * scale + 8 * scale + 1) := by
      calc
        3 * L ^ (scale * scale + 8 * scale) ≤ L * L ^ (scale * scale + 8 * scale) :=
          Nat.mul_le_mul_right _ hL
        _ = L ^ (scale * scale + 8 * scale + 1) := by ring
    have := hpow1 (scale * scale + 8 * scale)
    omega
  have hfinal : f * (1 + (L ^ (scale + 3) + 1) ^ 2 +
      (scale * L ^ 3 * L ^ (scale + 3) + 1) ^ scale) ≤
        L ^ (scale * scale + 8 * scale + 4) := by
    calc
      f * (1 + (L ^ (scale + 3) + 1) ^ 2 +
          (scale * L ^ 3 * L ^ (scale + 3) + 1) ^ scale) ≤
          L ^ 3 * L ^ (scale * scale + 8 * scale + 1) := Nat.mul_le_mul hf h5
      _ = L ^ (scale * scale + 8 * scale + 4) := by ring
  have htop : 2 + L ^ (scale * scale + 8 * scale + 4) ≤
      L ^ (scale * scale + 8 * scale + 5) := by
    have hstep : 3 * L ^ (scale * scale + 8 * scale + 4) ≤
        L ^ (scale * scale + 8 * scale + 5) := by
      calc
        3 * L ^ (scale * scale + 8 * scale + 4) ≤ L * L ^ (scale * scale + 8 * scale + 4) :=
          Nat.mul_le_mul_right _ hL
        _ = L ^ (scale * scale + 8 * scale + 5) := by ring
    have := hpow1 (scale * scale + 8 * scale + 4)
    omega
  unfold hsAnswerBitBudget hsAnswerCoeffCount
  have hfinal' :
      (1 + (L ^ (scale + 3) + 1) ^ 2 +
        (scale * L ^ 3 * L ^ (scale + 3) + 1) ^ scale) * f ≤
          L ^ (scale * scale + 8 * scale + 4) := by
    simpa [Nat.mul_comm] using hfinal
  omega

/-- The variety coefficient box makes the answer budget at least its grid scale.  This
is the lower comparison used when the circuit bound of `lemma4` is normalized by answer length. -/
theorem gridScale_le_hsAnswerBitBudget (L f r d gridSize : ℕ)
    (hgrid : L ≤ gridSize) (hf : 1 ≤ f) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    L ≤ hsAnswerBitBudget f r d gridSize := by
  let P := r * gridSize * d + 1
  have hbase : gridSize ≤ P := by
    dsimp only [P]
    calc
      gridSize = 1 * gridSize * 1 := by simp
      _ ≤ r * gridSize * d := Nat.mul_le_mul (Nat.mul_le_mul hr le_rfl) hd
      _ ≤ r * gridSize * d + 1 := Nat.le_add_right _ _
  have hPpos : 0 < P := by dsimp only [P]; omega
  have hpower : P ≤ P ^ r := by
    calc
      P = P ^ 1 := by simp
      _ ≤ P ^ r := Nat.pow_le_pow_right hPpos hr
  have hcount : P ^ r ≤ hsAnswerCoeffCount r d gridSize := by
    simpa [P] using hsVarietyCoeffCount_le r d gridSize
  have hmul : hsAnswerCoeffCount r d gridSize ≤
      hsAnswerCoeffCount r d gridSize * f :=
    Nat.le_mul_of_pos_right _ hf
  unfold hsAnswerBitBudget
  omega

/-- `K · clog₂ L` is eventually an arbitrarily small fraction of `L`: the square bound
`(K · clog₂ L)² ≤ L` of `exists_eventual_clogSquareBound` gives `K · clog₂ L ≤ √L`, and `√L ≤ γL`
once `L ≥ 1/γ²`. -/
theorem exists_eventual_clogLinearBound (K : ℕ) (hK : 0 < K) (γ : ℝ) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ L : ℕ, N ≤ L → (K : ℝ) * (Nat.clog 2 L : ℝ) ≤ γ * (L : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_eventual_clogSquareBound K hK
  refine ⟨max N₀ (Nat.ceil (1 / γ ^ 2)), fun L hL => ?_⟩
  have hL₀ : N₀ ≤ L := (le_max_left _ _).trans hL
  have hLγ : (1 : ℝ) / γ ^ 2 ≤ (L : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right N₀ (Nat.ceil (1 / γ ^ 2))).trans hL
  have hsq : ((K * Nat.clog 2 L : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) := by
    exact_mod_cast hN₀ L hL₀
  have hcast : ((K * Nat.clog 2 L : ℕ) : ℝ) = (K : ℝ) * (Nat.clog 2 L : ℝ) := by push_cast; ring
  rw [hcast] at hsq
  have hone : (1 : ℝ) ≤ γ ^ 2 * (L : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hLγ
    linarith
  have hnn : 0 ≤ (K : ℝ) * (Nat.clog 2 L : ℝ) := by positivity
  nlinarith [sq_nonneg ((K : ℝ) * (Nat.clog 2 L : ℝ) - γ * (L : ℝ)), hnn,
    mul_pos hγ (show (0:ℝ) < (L:ℝ) by nlinarith)]

end

end
end PCP.HarshaSudan
