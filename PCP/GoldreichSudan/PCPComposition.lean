import PCP.GoldreichSudan.StageThree.MIP
import PCP.Verifier.Query
import PCP.HarshaSudan.Schedule
import PCP.HarshaSudan.PCPClass
import PCP.HarshaSudan.PromiseLemma6
import PCP.HarshaSudan.AroraSudan.Lemma5CS
import PCP.HarshaSudan.Theorem2

/-!
# Goldreich–Sudan §4.3 — nearly linear PCPs, and Theorem 4.15

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes §4.3 of Goldreich–Sudan (GS): the class `PCP_{c,s}[r,q]`, the two
composition lemmas GS import from the literature — **Lemma 4.13** and **Lemma 4.14** — and
**Theorem 4.15** with its proof, whose Part 2 is the paper's headline **Theorem 2.3**.

## Modeling choices

* **`PCPSys` reuses `PCP.QueryPCPVerifier`** (module `PCP.Verifier.Query`) with
  `answerBits = 1` — GS count *bits* queried ("a 19-query PCP system", Theorem 2.3), so a
  query returns one bit — and randomness `Fin (2 ^ rand n)`, the same `Fin (2 ^ ·)` encoding that
  `PCP.GoldreichSudan.MIP` (module `PCP.GoldreichSudan.ThreeProver`) uses for `MIP_{c,s}`.
  It is the `PCP` counterpart of that `MIP`, so that Lemma 4.14 relates two structures of the
  same style. As with `MIP`, **`PCPSys` does not capture "probabilistic polynomial-time
  verifier"**: this library has no computability model, so `PCPSys` is the
  information-theoretic shadow of GS's complexity class.
  The final Theorem 2.3 statement `theorem23` also uses `PCP.HarshaSudan.PCPMembership`
  (module `PCP.HarshaSudan.PCPClass`), the class of Harsha–Sudan TR00-061 Definition 1, over
  bit-counted `PCP.HarshaSudan.RandTape r` instead of `Fin (2 ^ r)`. The Stage-III derivation
  uses the local `MIP`, while `theorem23` transports the corrected `PCP.HarshaSudan.theorem2`
  directly.
* **Lemma 4.13 is transported from the Arora–Sudan theorem with its circuit-size premise;
  Lemma 4.14 is formalized.** Lemma 4.13 is cited to "[3] or [5, 18]" (Arora–Sudan;
  Arora–Lund–Motwani–Sudan–Szegedy / Raz–Safra). Its external mathematical content is
  `PCP.HarshaSudan.lemma5_cs`; this file proves the separate-promise, finite-carrier, and
  logarithmic resource transport when the corresponding circuit-size witness is supplied
  (`lemma413`). GS's exact statement omits that premise (`ERRATA.md` E49).
  Lemma 4.14 is cited to "Lem. 2.6 in [15]"
  (Harsha–Sudan); its separate-promise finite proof goes through
  `PCP.HarshaSudan.lemma6_promise` and the finite-carrier transports below.
* **`RandomizedReduction`** (module `PCP.GoldreichSudan.StageThree.Basic`) carries the "SAT
  reduces probabilistically under `ℓ(n)`-length preserving reductions" half of Theorem 4.15's
  statement, with the same "no computability model" caveat documented there.

## Relation to `PCP.HarshaSudan.MIPMembership`

The module `PCP.HarshaSudan.MIPClass` (the formalization of Harsha–Sudan TR00-061) defines
`MIP_{c,s}[p,r,a]` as `PCP.HarshaSudan.MIPMembership p Stmt L c s r a`, over
`PCP.HarshaSudan.MIPVerifier`, with `Bool`-valued acceptance, bit-counted randomness
(`PCP.HarshaSudan.RandTape r`), `a`-bit answers (`PCP.HarshaSudan.Answer a = Fin a → Bool`), and a
`MIPMembership.mono` padding lemma. It differs from `PCP.GoldreichSudan.MIP` in three ways:
`Prop`- vs `Bool`-valued acceptance, `Fin (2 ^ r)` vs `Fin r → Bool` randomness, and a per-`n`
`Question` type carried as a field of the verifier vs of the membership. `PCP.GoldreichSudan.MIP`
also records `questionFintype`, which supplies the finite question sets needed here. Since
`PCP.GoldreichSudan.MIP` is what Corollaries 4.6/4.7 are stated in, §4.3 uses it, and the
finite-carrier transports below connect the two. (`PCP.BSVW03.ProverOneRound` is a third
structure of this kind.)

## Defects in the source

* **Theorem 4.15, Part 2 misprints the lower-order length exponent.** It
  reads "under `n^{1+O(√log n log log n)}`-length preserving reductions", but Corollary 4.7 —
  which Part 2's proof starts from — gives `n^{1+O((log log n)/√log n)}`, and Theorem 2.3, which
  Part 2 is said to imply, gives `exp((log n)^c)·n` for every `c > 1/2`, i.e. `n^{1+o(1)}`. As
  printed the bound is **superpolynomial** (`n^{√log n · log log n}` is
  `exp(Θ((log n)^{3/2} log log n))`) and contradicts the abstract's own `n^{1+o(1)}`. The
  `√log n` has been moved from denominator to numerator. The likely origin of the slip is
  visible: `n^{1+O((log log n)/√log n)}` equals `n · exp(O(√log n · log log n))`, so
  `√log n · log log n` *is* the right quantity — but it belongs in the exponent of `exp`
  alongside the standalone factor `n`, not in the exponent of `n`. The `(log log n)/√log n`
  correction is the mathematically consistent reading of this particular typo. The defect is
  proved, not merely asserted: see `printedExponent_atTop`, `printedBound_superpolynomial` and
  `intendedExponent_tendsto_one` below, and `ERRATA.md` entry E34.
* **The separate field-tower defect E47 changes the Stage-III leading coefficient from `1` to
  `2`.** The proper quadratic outer extension proved for A.2/A.4 gives Corollaries 4.6/4.7 leading
  randomness `2·log n` and length `n²`. Since Lemmas 4.13 and 4.14 add only lower-order terms,
  `theorem415_part1`, `theorem415_part2`, and `theorem23_stageThree_paper` keep that quadratic
  leading term. `theorem23` is not derived from Theorem 4.15, because the local `MIP` model
  omits the circuit-size premise needed by corrected Lemma 4.13 (E49); it uses the corrected
  Harsha–Sudan theorem directly.
* Theorem 4.15 says "16" and "19" *bits*; the proof says "16-bit PCP" and "19-bit PCP"
  while Theorem 2.3 says "19-query". Since `PCPSys` has `answerBits = 1`, bits and queries
  coincide and the discrepancy is vacuous here.

## Main definitions

* `PCPSys` — `PCP_{c,s}[r,q]` (§2.2, Theorem 2.3, used throughout §4.3).

## Main results

* `lemma413` — Lemma 4.13 with Arora–Sudan's circuit-size premise, from
  `PCP.HarshaSudan.lemma5_cs`.
* `lemma414` — formalized via the separate-promise Harsha–Sudan Lemma 6 and the finite-carrier
  transport; its explicit budget is `r + (p+5)*2^(p*a)`.
* `nineProvers`, `twelveProvers`, `sixteenQueries`, `nineteenQueries` — the prover/query
  arithmetic of Theorem 4.15's proof.
* `theorem415_part1`, `theorem415_part2` — the corrected quadratic statements, including their
  eventual randomness and length-preservation bounds. Part 2 uses the bounded
  Corollary-4.7 verifier and three circuit-size-preserving `lemma413` compositions, then
  `lemma414`; Part 1 uses Corollary 4.6 and two such compositions.
* `theorem23_stageThree_paper` — the corrected, quadratic form of Theorem 2.3 obtained from
  Stage III and Theorem 4.15 with circuit-size preservation; by E47 this construction does not
  give the printed linear leading factor.
* `theorem23` — the corrected Theorem 2.3: fixed `(6+δ)·log₂ n` randomness, 19 padded queries,
  exact queried-position compression, and identity reduction.
* `printedExponent_atTop`, `printedBound_superpolynomial`, `tendsto_logLog_div_sqrtLog_nhds_zero`,
  `intendedExponent_tendsto_one` — the erratum of Theorem 4.15, Part 2 as a checked claim: the
  printed lower-order exponent diverges, while the denominator-corrected paper expression tends
  to `1`. The E47-corrected construction instead has leading exponent `2`.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## The class `PCP_{c,s}[r,q]` -/

/-- **`PCP_{c,s}[r,q]`**: a promise problem family with YES/NO predicates `Valid`/`Invalid` has a
PCP system with completeness `c`, soundness `s`, randomness complexity `r(n)` and query
complexity `q(n)`.

The operational part reuses `PCP.QueryPCPVerifier` at `answerBits = 1` (GS count queried *bits*:
Theorem 2.3's "19-query PCP system"), with the `Fin (2 ^ ·)` randomness encoding of
`PCP.GoldreichSudan.MIP`.

**Not captured**: §2.2 requires the verifier to be a *probabilistic polynomial-time*
oracle machine, and bounds the proof length. This library has no computability model, so this
structure fixes only the randomness/query budgets and the completeness/soundness thresholds. The
proof length is carried as the plain field `proofSize` with no semantics attached beyond indexing
the proof table — the same convention the module `PCP.GoldreichSudan.GapPCS` uses for
Definition A.1's circuit-size parameter. -/
structure PCPSys (c s : ℝ) (rand qry : ℕ → ℕ) (Instance : ℕ → Type)
    (Valid Invalid : ∀ n, Instance n → Prop) where
  /-- The proof-table length at input size `n`. -/
  proofSize : ℕ → ℕ
  /-- The verifier at input size `n`: `qry n` one-bit queries into a `proofSize n`-entry table,
  on `rand n` coins. -/
  verifier : ∀ n : ℕ, PCP.QueryPCPVerifier (Instance n) (proofSize n) 1 (qry n)
    (Fin (2 ^ rand n))
  /-- **Completeness** (§2.2): valid instances admit a proof accepted with
  probability at least `c`. -/
  completeness : ∀ (n : ℕ) (φ : Instance n), Valid n φ →
    ∃ π : PCP.QueryProof (proofSize n) 1, c ≤ (verifier n).acceptanceProb φ π
  /-- **Soundness** (§2.2): promised NO-instances are accepted by every proof with
  probability at most `s`. Instances outside both sides of the promise impose no obligation. -/
  soundness : ∀ (n : ℕ) (φ : Instance n), Invalid n φ →
    ∀ π : PCP.QueryProof (proofSize n) 1, (verifier n).acceptanceProb φ π ≤ s

/-! ## Translation between the GS and Harsha–Sudan (HS) verifier formats -/

/-- The bit-string random tape `PCP.HarshaSudan.RandTape r` of the Harsha–Sudan formalization,
identified with the `Fin (2^r)` randomness used in this component. This is the only change of
random source in the Lemma-4.14 transport. -/
noncomputable def finRandEquiv (r : ℕ) : Fin (2 ^ r) ≃ PCP.HarshaSudan.RandTape r :=
  (Fintype.equivFinOfCardEq (by
    simp : Fintype.card (PCP.HarshaSudan.RandTape r) = 2 ^ r)).symm

/-- The Harsha–Sudan answer alphabet `Fin a → Bool`, identified with the `Fin (2^a)` alphabet
used in this component. -/
noncomputable def bitAnswerEquiv (a : ℕ) : (Fin a → Bool) ≃ Fin (2 ^ a) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Convert a one-round verifier with `Fin (2^r)` randomness and `Fin (2^a)` answers into the
Boolean, bit-counted `PCP.HarshaSudan.MIPVerifier` used by the Harsha–Sudan composition. -/
noncomputable def smallMIPVerifierOfAlmost
    {p : ℕ} {Stmt Question : Type*} [Fintype Question] {r a : ℕ}
    (V : PCP.BSVW03.ProverOneRound p Stmt (Fin (2 ^ r)) Question (Fin (2 ^ a))) :
    PCP.HarshaSudan.MIPVerifier p Stmt Question r a := by
  classical
  exact {
    query := fun φ R i => V.query i φ ((finRandEquiv r).symm R)
    accept := fun φ R answers =>
      if V.decide φ ((finRandEquiv r).symm R)
          (fun i => bitAnswerEquiv a (answers i)) then true else false
  }

/-- Pointwise correctness of the finite-carrier verifier translation. -/
theorem smallMIPVerifierOfAlmost_accepts_iff
    {p : ℕ} {Stmt Question : Type*} [Fintype Question] {r a : ℕ}
    (V : PCP.BSVW03.ProverOneRound p Stmt (Fin (2 ^ r)) Question (Fin (2 ^ a)))
    (φ : Stmt) (strat : PCP.HarshaSudan.MIPVerifier.Provers p Question a)
    (R : PCP.HarshaSudan.RandTape r) :
    (smallMIPVerifierOfAlmost V).accepts φ strat R ↔
      V.accepts φ (fun i q => bitAnswerEquiv a (strat i q)) ((finRandEquiv r).symm R) := by
  simp [PCP.HarshaSudan.MIPVerifier.accepts, smallMIPVerifierOfAlmost,
    PCP.BSVW03.ProverOneRound.accepts]

/-- The verifier translation preserves the complete finite acceptance probability, not merely
each pointwise decision. -/
theorem smallMIPVerifierOfAlmost_acceptanceProb_eq
    {p : ℕ} {Stmt Question : Type*} [Fintype Question] {r a : ℕ}
    (V : PCP.BSVW03.ProverOneRound p Stmt (Fin (2 ^ r)) Question (Fin (2 ^ a)))
    (φ : Stmt) (strat : PCP.HarshaSudan.MIPVerifier.Provers p Question a) :
    (smallMIPVerifierOfAlmost V).acceptanceProb φ strat =
      V.acceptanceProb φ (fun i q => bitAnswerEquiv a (strat i q)) := by
  change Probability.eventProb (fun R : PCP.HarshaSudan.RandTape r =>
      (smallMIPVerifierOfAlmost V).accepts φ strat R) = _
  have heq := Probability.eventProb_equiv (finRandEquiv r)
    (fun R : Fin (2 ^ r) =>
      V.accepts φ (fun i q => bitAnswerEquiv a (strat i q)) R)
    (fun R : PCP.HarshaSudan.RandTape r => (smallMIPVerifierOfAlmost V).accepts φ strat R)
    (fun R => by
      simpa only [Equiv.symm_apply_apply] using
        (smallMIPVerifierOfAlmost_accepts_iff V φ strat (finRandEquiv r R)).symm)
  rw [← heq]
  rfl

/-- Transport an `MIP` with soundness `s < γ` to a Harsha–Sudan `MIPPromiseMembership`, whose
soundness condition asks for acceptance probability strictly below `γ`. The separate
`Valid`/`Invalid` predicates are kept. -/
noncomputable def promiseMIPOfAlmost
    {p : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop} {r a : ℕ → ℕ} {s γ : ℝ}
    (M : MIP p 1 s r a Instance Valid Invalid) (hs : s < γ) :
    PCP.HarshaSudan.MIPPromiseMembership p Instance Valid Invalid 1 γ r a := by
  letI : ∀ n, Fintype (M.Question n) := M.questionFintype
  exact {
    Question := M.Question
    verifier := fun n => smallMIPVerifierOfAlmost (M.verifier n)
    completeness := by
      intro n φ hφ
      obtain ⟨strat, hstrat⟩ := M.completeness n φ hφ
      refine ⟨fun i q => (bitAnswerEquiv (a n)).symm (strat i q), ?_⟩
      rw [smallMIPVerifierOfAlmost_acceptanceProb_eq]
      simpa using hstrat
    soundness := by
      intro n φ hφ strat
      rw [smallMIPVerifierOfAlmost_acceptanceProb_eq]
      exact lt_of_le_of_lt
        (M.soundness n φ hφ (fun i q => bitAnswerEquiv (a n) (strat i q))) hs
  }

/-- Reindex a bit-counted query PCP verifier from `RandTape r` to `Fin (2^r)`. -/
noncomputable def finPCPVerifierOfSmall
    {Stmt : Type*} {proofSize q r : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize 1 q (PCP.HarshaSudan.RandTape r)) :
    PCP.QueryPCPVerifier Stmt proofSize 1 q (Fin (2 ^ r)) where
  query := fun φ R i => V.query φ (finRandEquiv r R) i
  acceptLocal := fun φ R answers => V.acceptLocal φ (finRandEquiv r R) answers
  validProof := V.validProof

/-- The finite random-carrier PCP translation preserves acceptance probability for every proof
table. -/
theorem finPCPVerifierOfSmall_acceptanceProb_eq
    {Stmt : Type*} {proofSize q r : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize 1 q (PCP.HarshaSudan.RandTape r))
    (φ : Stmt) (π : PCP.QueryProof proofSize 1) :
    (finPCPVerifierOfSmall V).acceptanceProb φ π = V.acceptanceProb φ π := by
  change Probability.eventProb (fun R : Fin (2 ^ r) => V.accepts φ π (finRandEquiv r R)) = _
  have heq := Probability.eventProb_equiv (finRandEquiv r)
    (fun R : Fin (2 ^ r) => V.accepts φ π (finRandEquiv r R))
    (fun R : PCP.HarshaSudan.RandTape r => V.accepts φ π R)
    (fun _ => Iff.rfl)
  exact heq

/-- Transport a Harsha–Sudan promise PCP back to a `PCPSys`. -/
noncomputable def pcpsysOfSmallPromise
    {Instance : ℕ → Type} {Valid Invalid : ∀ n, Instance n → Prop}
    {c s : ℝ} {r q : ℕ → ℕ}
    (P : PCP.HarshaSudan.PCPPromiseMembership Instance Valid Invalid c s r q) :
    PCPSys c s r q Instance Valid Invalid where
  proofSize := P.proofSize
  verifier := fun n => finPCPVerifierOfSmall (P.verifier n)
  completeness := by
    intro n φ hφ
    obtain ⟨π, hπ⟩ := P.completeness n φ hφ
    refine ⟨π, ?_⟩
    rw [finPCPVerifierOfSmall_acceptanceProb_eq]
    exact hπ
  soundness := by
    intro n φ hφ π
    rw [finPCPVerifierOfSmall_acceptanceProb_eq]
    exact (P.soundness n φ hφ π).le

/-- Transport a language-relative `PCP.HarshaSudan.PCPMembership` witness to the separate-promise
`PCPSys` interface, taking the NO side to be the literal complement of the language. -/
noncomputable def pcpsysOfSmallLanguage
    {Instance : ℕ → Type} {Valid : ∀ n, Instance n → Prop}
    {c s : ℝ} {r q : ℕ → ℕ}
    (P : PCP.HarshaSudan.PCPMembership Instance Valid c s r q) :
    PCPSys c s r q Instance Valid (fun n x => ¬ Valid n x) where
  proofSize := P.proofSize
  verifier := fun n => finPCPVerifierOfSmall (P.verifier n)
  completeness := by
    intro n φ hφ
    obtain ⟨π, hπ⟩ := P.completeness n φ hφ
    refine ⟨π, ?_⟩
    rw [finPCPVerifierOfSmall_acceptanceProb_eq]
    exact hπ
  soundness := by
    intro n φ hφ π
    rw [finPCPVerifierOfSmall_acceptanceProb_eq]
    exact (P.soundness n φ hφ π).le

/-- The identity reduction from sized 3SAT to its language/complement promise. Its one-point
coin spaces make the two-stage NO probability exactly one, and its target length is exactly the
source family index. -/
noncomputable def sizedThreeSATIdentityReduction :
    RandomizedReduction PCP.SizedThreeSAT
      (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
      PCP.SizedThreeSAT
      (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
      (fun _ φ => ¬ PCP.sizedThreeSATSatisfiable φ)
      (fun n _ => n) (fun n => n) where
  OuterCoins := fun _ _ => PUnit
  InnerCoins := fun _ _ _ => PUnit
  map := fun _ φ _ _ => φ
  length_le := by simp
  maps_yes := by simp
  maps_no := by
    intro n φ hφ
    simp [Probability.avg, Probability.eventProb, hφ]
    norm_num

/-- The zero-prover case of Lemma 4.14. With no answers the verifier's decision does not depend on
a proof table, so seven ignored one-bit queries into a one-entry proof preserve its acceptance
probability. This makes `lemma414` hold also at `p = 0`; the Harsha–Sudan composition is used
only when `p > 0`. -/
noncomputable def zeroPCPVerifierOfMIP
    {Stmt Question : Type*} {r a : ℕ}
    (V : PCP.BSVW03.ProverOneRound 0 Stmt (Fin (2 ^ r)) Question (Fin (2 ^ a))) :
    PCP.QueryPCPVerifier Stmt 1 1 7 (Fin (2 ^ r)) where
  query := fun _ _ _ => 0
  acceptLocal := fun φ R _ => V.decide φ R (fun i => Fin.elim0 i)
  validProof := fun _ _ => True

/-- The zero-prover verifier preserves every proof's acceptance probability. -/
theorem zeroPCPVerifierOfMIP_acceptanceProb_eq
    {Stmt Question : Type*} {r a : ℕ}
    (V : PCP.BSVW03.ProverOneRound 0 Stmt (Fin (2 ^ r)) Question (Fin (2 ^ a)))
    (φ : Stmt) (π : PCP.QueryProof 1 1) :
    (zeroPCPVerifierOfMIP V).acceptanceProb φ π =
      V.acceptanceProb φ (fun i q => Fin.elim0 i) := by
  apply congrArg Probability.eventProb
  funext R
  rfl

/-- The zero-prover case of Lemma 4.14 as a `PCPSys` with 7 queries. -/
noncomputable def zeroPCPSysOfMIP
    {c s : ℝ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop} {r a : ℕ → ℕ}
    (M : MIP 0 c s r a Instance Valid Invalid) :
    PCPSys c s r (fun _ => 7) Instance Valid Invalid where
  proofSize := fun _ => 1
  verifier := fun n => zeroPCPVerifierOfMIP (M.verifier n)
  completeness := by
    intro n φ hφ
    obtain ⟨strat, hstrat⟩ := M.completeness n φ hφ
    refine ⟨fun _ => 0, ?_⟩
    rw [zeroPCPVerifierOfMIP_acceptanceProb_eq]
    have hstrat' : strat = fun i q => Fin.elim0 i := by
      funext i
      exact Fin.elim0 i
    simpa [hstrat'] using hstrat
  soundness := by
    intro n φ hφ π
    rw [zeroPCPVerifierOfMIP_acceptanceProb_eq]
    exact M.soundness n φ hφ (fun i q => Fin.elim0 i)

/-- Query-image compression for proof length. Harsha–Sudan observe that only the proof
positions named by the verifier can affect acceptance, so a verifier using `r` random bits and
`q` one-bit queries can be re-encoded with at most `2^(r+q)` proof positions. The module
`PCP.HarshaSudan.PCPClass` contains the finite queried-position compression; this theorem
transports it to the `Fin (2^r)` randomness encoding used by `PCPSys`. -/
theorem exists_pcpsys_proofSize_le
    {c s : ℝ} {rand : ℕ → ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop}
    (V : PCPSys c s rand (fun _ => 19) Instance Valid Invalid) :
    ∃ V' : PCPSys c s rand (fun _ => 19) Instance Valid Invalid,
      ∀ n, V'.proofSize n ≤ 2 ^ (rand n + 19) := by
  let N : ℕ → ℕ := fun n => 2 ^ (rand n + 19)
  have hcard : ∀ n φ,
      (PCP.QueryPCPVerifier.queriedPositions (V.verifier n) φ).card ≤ N n := by
    intro n φ
    calc
      (PCP.QueryPCPVerifier.queriedPositions (V.verifier n) φ).card ≤
          Fintype.card (Fin (2 ^ rand n)) * 19 :=
        PCP.QueryPCPVerifier.queriedPositions_card_le (V.verifier n) φ
      _ = 2 ^ rand n * 19 := by simp
      _ ≤ 2 ^ rand n * 2 ^ 19 := by
        exact Nat.mul_le_mul_left _ (by norm_num)
      _ = N n := by simp [N, pow_add]
  let V' : PCPSys c s rand (fun _ => 19) Instance Valid Invalid := {
    proofSize := N
    verifier := fun n =>
      PCP.QueryPCPVerifier.compressToQueriedPositions (V.verifier n) (N n) (hcard n)
    completeness := fun n φ hφ => by
      obtain ⟨π, hπ⟩ := V.completeness n φ hφ
      refine ⟨PCP.QueryPCPVerifier.compressProof (V.verifier n) (N n) (hcard n) φ π, ?_⟩
      rw [PCP.QueryPCPVerifier.compressToQueriedPositions_acceptanceProb_compressProof]
      exact hπ
    soundness := fun n φ hφ π => by
      rw [PCP.QueryPCPVerifier.compressToQueriedPositions_acceptanceProb_expandProof]
      exact V.soundness n φ hφ _ }
  refine ⟨V', ?_⟩
  intro n
  exact le_rfl

/-! ## Lemma 4.13 — proof composition -/

/-- The instances satisfying one of the two sides of the promise. This lets the
language-complement formulation of `PCP.HarshaSudan.lemma5_cs` keep the separate
`Valid`/`Invalid` predicates of `MIP` without strengthening the promise. -/
def Lemma413PromiseStmt (Instance : ℕ → Type)
    (Valid Invalid : ∀ n, Instance n → Prop) (n : ℕ) :=
  {φ : Instance n // Valid n φ ∨ Invalid n φ}

/-- The YES-language on `Lemma413PromiseStmt`. -/
def lemma413PromiseValid {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop}
    (n : ℕ) (φ : Lemma413PromiseStmt Instance Valid Invalid n) : Prop :=
  Valid n φ.1

/-- Restrict an `MIP` to the promise instances `Lemma413PromiseStmt` and transport its
finite randomness and answer alphabets to the bit-counted Harsha–Sudan `MIPMembership`. The strict
margin `μ < ε` converts the `≤ μ` soundness convention of `MIP` to the `< ε` convention of
Harsha–Sudan. -/
noncomputable def smallMIPMembershipOfAlmostPromise
    {p : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop} {r a : ℕ → ℕ} {μ ε : ℝ}
    (M : MIP p 1 μ r a Instance Valid Invalid) (hμε : μ < ε) :
    PCP.HarshaSudan.MIPMembership p (Lemma413PromiseStmt Instance Valid Invalid)
      lemma413PromiseValid 1 ε r a := by
  letI : ∀ n, Fintype (M.Question n) := M.questionFintype
  exact {
    Question := M.Question
    verifier := fun n => {
      query := fun φ R i => (smallMIPVerifierOfAlmost (M.verifier n)).query φ.1 R i
      accept := fun φ R answers =>
        (smallMIPVerifierOfAlmost (M.verifier n)).accept φ.1 R answers }
    completeness := by
      intro n φ hφ
      obtain ⟨strat, hstrat⟩ := M.completeness n φ.1 hφ
      refine ⟨fun i q => (bitAnswerEquiv (a n)).symm (strat i q), ?_⟩
      change 1 ≤ (smallMIPVerifierOfAlmost (M.verifier n)).acceptanceProb φ.1
        (fun i q => (bitAnswerEquiv (a n)).symm (strat i q))
      rw [smallMIPVerifierOfAlmost_acceptanceProb_eq]
      simpa using hstrat
    soundness := by
      intro n φ hφ strat
      change (smallMIPVerifierOfAlmost (M.verifier n)).acceptanceProb φ.1 strat < ε
      rw [smallMIPVerifierOfAlmost_acceptanceProb_eq]
      have hInvalid : Invalid n φ.1 := φ.2.resolve_left hφ
      exact lt_of_le_of_lt
        (M.soundness n φ.1 hInvalid
          (fun i q => bitAnswerEquiv (a n) (strat i q)))
        hμε }

open scoped Classical in
/-- A Frontier bound on the bit-packed decision circuit supplies the cube
certificate for the same promise-restricted MIP. The bit lengths and the
circuit-size bound are preserved. -/
theorem mipMembershipCube_of_frontierDecision
    {p : ℕ} {Instance : ℕ → Type} {Valid Invalid : ∀ n, Instance n → Prop}
    {r a size : ℕ → ℕ} {μ ε : ℝ}
    (M : MIP p 1 μ r a Instance Valid Invalid) (hμε : μ < ε)
    (hanswer : ∀ n, NeZero (p * a n)) (D : ℕ)
    (hsize : ∀ n, size n ≤ (a n + 2) ^ D)
    (hCircuit : ∀ n (z : Instance n) (R : Fin (2 ^ r n)),
      letI := hanswer n
      Cslib.Circuits.ecomplexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single fun bits => decide ((M.verifier n).decide z R
          (fun i => PCP.HarshaSudan.algBitAnswerFinEquiv (a n)
            ((PCP.HarshaSudan.answerFlatten p (a n)).symm bits i)))) ≤ size n) :
    Nonempty (PCP.HarshaSudan.AroraSudan.MIPMembershipCube.{0} p
      (Lemma413PromiseStmt Instance Valid Invalid) lemma413PromiseValid ε r a size) := by
  refine ⟨{
    membership := smallMIPMembershipOfAlmostPromise M hμε
    answerNeZero := hanswer
    sizeExponent := D
    size_le := hsize
    decision := ?_ }⟩
  intro n z R
  letI := hanswer n
  obtain ⟨c, heval, hc⟩ := Cslib.Circuits.ecomplexity_le_iff.mp
    (hCircuit n z.1 ((finRandEquiv (r n)).symm R))
  apply PCP.HarshaSudan.AroraSudan.cubeDecisionCertificate_of_frontier c hc
  intro bits
  rw [Cslib.Circuits.Circuit.computes_single_iff.mp heval bits]
  simp only [PCP.HarshaSudan.MIPVerifier.decisionFunction, smallMIPMembershipOfAlmostPromise,
    smallMIPVerifierOfAlmost]
  rw [show bitAnswerEquiv (a n) = PCP.HarshaSudan.algBitAnswerFinEquiv (a n) from rfl]
  simp

/-- The three-prover circuit budget fits the polynomial envelope of Lemma 4.13. -/
theorem threeProverDecisionSize_le (a : ℕ) : 1000 * a ^ 6 ≤ (a + 2) ^ 16 := by
  calc
    1000 * a ^ 6 ≤ 2 ^ 10 * (a + 2) ^ 6 := by gcongr <;> norm_num
    _ ≤ (a + 2) ^ 10 * (a + 2) ^ 6 := by gcongr; omega
    _ = (a + 2) ^ 16 := by rw [← pow_add]

/-- Run a Harsha–Sudan verifier for the promise instances as a one-round verifier on all
instances. `none` supplies a total question on inputs outside the promise; such inputs are
rejected and impose no completeness or soundness obligation. -/
noncomputable def almostMIPVerifierOfSmallPromise
    {p n r a : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop}
    {Question : Type*} [Fintype Question]
    (V : PCP.HarshaSudan.MIPVerifier p
      (Lemma413PromiseStmt Instance Valid Invalid n) Question r a) :
    PCP.BSVW03.ProverOneRound p (Instance n) (Fin (2 ^ r))
      (Option Question) (Fin (2 ^ a)) := by
  classical
  exact {
    query := fun i φ R =>
      if h : Valid n φ ∨ Invalid n φ then
        some (V.query ⟨φ, h⟩ (finRandEquiv r R) i)
      else
        none
    decide := fun φ R answers =>
      if h : Valid n φ ∨ Invalid n φ then
        V.accept ⟨φ, h⟩ (finRandEquiv r R)
          (fun i => (bitAnswerEquiv a).symm (answers i)) = true
      else
        False }

/-- The promise lift preserves the complete finite acceptance probability on every promised
statement and every strategy. -/
theorem almostMIPVerifierOfSmallPromise_acceptanceProb_eq
    {p n r a : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop}
    {Question : Type*} [Fintype Question]
    (V : PCP.HarshaSudan.MIPVerifier p
      (Lemma413PromiseStmt Instance Valid Invalid n) Question r a)
    (φ : Instance n) (hφ : Valid n φ ∨ Invalid n φ)
    (strat : PCP.BSVW03.ProverOneRound.Strategy p
      (Option Question) (Fin (2 ^ a))) :
    (almostMIPVerifierOfSmallPromise V).acceptanceProb φ strat =
      V.acceptanceProb ⟨φ, hφ⟩
        (fun i q => (bitAnswerEquiv a).symm (strat i (some q))) := by
  change Probability.eventProb (fun R : Fin (2 ^ r) =>
      (almostMIPVerifierOfSmallPromise V).accepts φ strat R) =
    Probability.eventProb (fun R : PCP.HarshaSudan.RandTape r =>
      V.accepts ⟨φ, hφ⟩
        (fun i q => (bitAnswerEquiv a).symm (strat i (some q))) R)
  apply Probability.eventProb_equiv (finRandEquiv r)
  intro R
  simp [PCP.BSVW03.ProverOneRound.accepts, PCP.HarshaSudan.MIPVerifier.accepts,
    almostMIPVerifierOfSmallPromise, hφ]

/-- Lift a composed Harsha–Sudan verifier on the promise instances back to an `MIP` for the
original promise problem. -/
noncomputable def almostMIPOfSmallPromise
    {p : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop} {r a : ℕ → ℕ} {σ μ₁ : ℝ}
    (S : PCP.HarshaSudan.MIPMembership p
      (Lemma413PromiseStmt Instance Valid Invalid) lemma413PromiseValid 1 σ r a)
    (hdisjoint : ∀ n φ, Invalid n φ → ¬ Valid n φ)
    (hσ : σ ≤ μ₁) :
    MIP p 1 μ₁ r a Instance Valid Invalid := by
  classical
  exact {
    Question := fun n => Option (S.Question n)
    questionFintype := fun _ => inferInstance
    verifier := fun n => almostMIPVerifierOfSmallPromise (S.verifier n)
    completeness := by
      intro n φ hφ
      obtain ⟨strat, hstrat⟩ :=
        S.completeness n ⟨φ, Or.inl hφ⟩ hφ
      let strat' : PCP.BSVW03.ProverOneRound.Strategy p
          (Option (S.Question n)) (Fin (2 ^ a n)) :=
        fun i q => match q with
          | some q' => bitAnswerEquiv (a n) (strat i q')
          | none => 0
      refine ⟨strat', ?_⟩
      rw [almostMIPVerifierOfSmallPromise_acceptanceProb_eq
        (S.verifier n) φ (Or.inl hφ)]
      simpa [strat'] using hstrat
    soundness := by
      intro n φ hφ strat
      rw [almostMIPVerifierOfSmallPromise_acceptanceProb_eq
        (S.verifier n) φ (Or.inr hφ)]
      exact (S.soundness n ⟨φ, Or.inr hφ⟩
        (hdisjoint n φ hφ)
        (fun i q => (bitAnswerEquiv (a n)).symm (strat i (some q)))).le.trans hσ }

/-- Perfect completeness and soundness below one force the two promise sides to be disjoint. -/
theorem invalid_not_valid_of_mip_soundness_lt_one
    {p : ℕ} {Instance : ℕ → Type}
    {Valid Invalid : ∀ n, Instance n → Prop} {r a : ℕ → ℕ} {μ : ℝ}
    (M : MIP p 1 μ r a Instance Valid Invalid) (hμ : μ < 1) :
    ∀ n φ, Invalid n φ → ¬ Valid n φ := by
  intro n φ hInvalid hValid
  obtain ⟨strat, hcomplete⟩ := M.completeness n φ hValid
  have hsound := M.soundness n φ hInvalid strat
  linarith

/-- Convert the integer base-two ceiling logarithm in `PCP.HarshaSudan.lemma5_cs` to the natural
logarithm convention of GS Lemma 4.13. -/
theorem cast_clog_two_add_two_le (a : ℕ) :
    (Nat.clog 2 (a + 2) : ℝ) ≤
      (2 / Real.log 2) * Real.log ((a : ℝ) + 2) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 ≤ Real.log ((a : ℝ) + 2) := by
    apply Real.log_le_log
    · norm_num
    · exact_mod_cast (show 2 ≤ a + 2 by omega)
  have h := cast_clog_two_le_logb_add_one (a + 2) (by omega)
  rw [Real.logb] at h
  norm_num only [Nat.cast_add, Nat.cast_ofNat] at h
  have hone : (1 : ℝ) ≤ Real.log ((a : ℝ) + 2) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    simpa using hL
  calc
    (Nat.clog 2 (a + 2) : ℝ) ≤
        Real.log ((a : ℝ) + 2) / Real.log 2 + 1 := h
    _ ≤ 2 * (Real.log ((a : ℝ) + 2) / Real.log 2) := by linarith
    _ = (2 / Real.log 2) * Real.log ((a : ℝ) + 2) := by ring
/-- **Lemma 4.13 with Arora--Sudan Definition 5's circuit-size premise.**

The input carries both GS's separate-promise MIP witness and the corresponding bit-counted
`MIPMembershipCS` witness on the promise carrier. Resource constants are chosen after
that witness because they depend on its uniform circuit-size exponent.
The output retains the composed circuit bound for subsequent compositions, at any larger
soundness threshold, without changing the composed verifier. -/
theorem lemma413 (μ₁ : ℝ) (hμ₁ : 0 < μ₁) (p : ℕ) :
    ∃ μ ε : ℝ, 0 < μ ∧ μ < ε ∧ ε ≤ 1 ∧
      ∀ (r a size : ℕ → ℕ) (Instance : ℕ → Type)
        (Valid Invalid : ∀ n, Instance n → Prop),
        Nonempty (MIP p 1 μ r a Instance Valid Invalid) →
        Nonempty (PCP.HarshaSudan.AroraSudan.MIPMembershipCube.{0} p
          (Lemma413PromiseStmt Instance Valid Invalid) lemma413PromiseValid
          ε r a size) →
        ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
          ∃ r' a' : ℕ → ℕ,
            (∀ n : ℕ, (r' n : ℝ) ≤
              (r n : ℝ) + c₁ * Real.log ((a n : ℝ) + 2)) ∧
            (∀ n : ℕ, (a' n : ℝ) ≤
              c₂ * (Real.log ((a n : ℝ) + 2)) ^ c₃) ∧
            Nonempty (MIP (p + 3) 1 μ₁ r' a' Instance Valid Invalid) ∧
            ∃ size' : ℕ → ℕ, ∀ η : ℝ, μ₁ ≤ η →
              Nonempty (PCP.HarshaSudan.AroraSudan.MIPMembershipCube.{0} (p + 3)
                (Lemma413PromiseStmt Instance Valid Invalid) lemma413PromiseValid
                η r' a' size') := by
  let α : ℝ := 14 + 4 * 2 ^ p
  have hα : 0 < α := by dsimp [α]; positivity
  let τ : ℝ := min (μ₁ / α) (1 / 2)
  let ε : ℝ := τ ^ (2 * p + 2)
  let μ : ℝ := ε / 2
  have hτpos : 0 < τ := by
    dsimp [τ]
    exact lt_min (by positivity) (by norm_num)
  have hτle : α * τ ≤ μ₁ := by
    have h : τ ≤ μ₁ / α := by
      dsimp [τ]
      exact min_le_left _ _
    calc
      α * τ ≤ α * (μ₁ / α) := mul_le_mul_of_nonneg_left h hα.le
      _ = μ₁ := by field_simp
  have hτlt : τ < 1 :=
    (min_le_right (μ₁ / α) (1 / 2)).trans_lt (by norm_num)
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  have hεlt : ε < 1 := by
    dsimp [ε]
    exact pow_lt_one₀ hτpos.le hτlt (by omega)
  have hμpos : 0 < μ := by
    dsimp [μ]
    positivity
  have hμε : μ < ε := by
    dsimp [μ]
    linarith
  have hμlt : μ < 1 := hμε.trans hεlt
  refine ⟨μ, ε, hμpos, hμε, hεlt.le, ?_⟩
  intro r a size Instance Valid Invalid hM hCS
  obtain ⟨M⟩ := hM
  obtain ⟨MC⟩ := hCS
  obtain ⟨d₁, d₂, d₃, hd₂, r', a', size', hr', ha', hS⟩ :=
    PCP.HarshaSudan.AroraSudan.exists_composedMembershipCS p ε hεpos hεlt.le
      MC.membership MC.answerNeZero MC.sizeExponent MC.size_le MC.decision
  obtain ⟨SCS⟩ := hS
  let S := SCS.membership
  let K : ℝ := 2 / Real.log 2
  let c₁ : ℝ := ((d₁ : ℝ) + 1) * K
  let c₂ : ℝ := ((d₂ : ℝ) * K ^ d₃) / Real.log 2
  let c₃ : ℝ := (d₃ + 1 : ℕ)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hroot : ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) = τ := by
    dsimp [ε]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hτpos.le]
    have hexp :
        ((2 * p + 2 : ℕ) : ℝ) * ((1 : ℝ) / (2 * (p : ℝ) + 2)) = 1 := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_one]
  have hsigma : α * ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) ≤ μ₁ := by
    rw [hroot]
    exact hτle
  have hdisjoint : ∀ n φ, Invalid n φ → ¬ Valid n φ :=
    invalid_not_valid_of_mip_soundness_lt_one M hμlt
  refine ⟨c₁, c₂, c₃, ?_, ?_, ?_, r', a', ?_, ?_,
    ⟨almostMIPOfSmallPromise S hdisjoint hsigma⟩, size', ?_⟩
  · dsimp [c₁]
    positivity
  · dsimp [c₂]
    have hd₂R : (0 : ℝ) < d₂ := by exact_mod_cast hd₂
    positivity
  · dsimp [c₃]
    positivity
  · intro n
    have hrR : (r' n : ℝ) ≤ (r n : ℝ) +
        (d₁ : ℝ) * (Nat.clog 2 (a n + 2) : ℝ) := by
      exact_mod_cast hr' n
    have hclog := cast_clog_two_add_two_le (a n)
    have hL : 0 ≤ Real.log ((a n : ℝ) + 2) :=
      Real.log_nonneg (by
        have ha0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
        linarith)
    calc
      (r' n : ℝ) ≤ (r n : ℝ) +
          (d₁ : ℝ) * (Nat.clog 2 (a n + 2) : ℝ) := hrR
      _ ≤ (r n : ℝ) + (d₁ : ℝ) *
          (K * Real.log ((a n : ℝ) + 2)) := by
        gcongr
      _ ≤ (r n : ℝ) + c₁ * Real.log ((a n : ℝ) + 2) := by
        dsimp [c₁]
        nlinarith [mul_nonneg hK.le hL]
  · intro n
    let L : ℝ := Real.log ((a n : ℝ) + 2)
    have hLbound : Real.log 2 ≤ L := by
      dsimp [L]
      apply Real.log_le_log
      · norm_num
      · exact_mod_cast (show 2 ≤ a n + 2 by omega)
    have hL : 0 < L := hlog2.trans_le hLbound
    have hclog : (Nat.clog 2 (a n + 2) : ℝ) ≤ K * L := by
      simpa [K, L] using cast_clog_two_add_two_le (a n)
    have haR : (a' n : ℝ) ≤
        (d₂ : ℝ) * (Nat.clog 2 (a n + 2) : ℝ) ^ d₃ := by
      exact_mod_cast ha' n
    dsimp [c₂, c₃]
    rw [Real.rpow_natCast]
    change (a' n : ℝ) ≤
      (((d₂ : ℝ) * K ^ d₃) / Real.log 2) * L ^ (d₃ + 1)
    calc
      (a' n : ℝ) ≤
          (d₂ : ℝ) * (Nat.clog 2 (a n + 2) : ℝ) ^ d₃ := haR
      _ ≤ (d₂ : ℝ) * (K * L) ^ d₃ := by gcongr
      _ = (d₂ : ℝ) * K ^ d₃ * L ^ d₃ := by rw [mul_pow]; ring
      _ ≤ (((d₂ : ℝ) * K ^ d₃) / Real.log 2) * L ^ (d₃ + 1) := by
        rw [pow_succ]
        calc
          (d₂ : ℝ) * K ^ d₃ * L ^ d₃ =
              ((d₂ : ℝ) * K ^ d₃ * L ^ d₃) * 1 := by ring
          _ ≤ ((d₂ : ℝ) * K ^ d₃ * L ^ d₃) *
              (L / Real.log 2) := by
            gcongr
            rw [le_div_iff₀ hlog2]
            simpa using hLbound
          _ = (((d₂ : ℝ) * K ^ d₃) / Real.log 2) *
              (L ^ d₃ * L) := by ring
  · intro η hη
    refine ⟨{
      membership := {
        SCS.membership with
        soundness := fun n φ hφ strat =>
          (SCS.membership.soundness n φ hφ strat).trans_le (hsigma.trans hη) }
      answerNeZero := SCS.answerNeZero
      decision := SCS.decision
      sizeExponent := SCS.sizeExponent
      size_le := SCS.size_le }⟩

/-! ## Lemma 4.14 — terminating the recursion -/

/-- **Lemma 4.14** ("Lem. 2.6 in [15]"):

> For every `ε > 0` and `p < ∞`, there exists a `γ > 0` such that for every `r, a : Z⁺ → Z⁺`,
> `MIP_{1,γ}[p, r, a] ⊆ PCP_{1, ½+ε}[r + O(2^{pa}), p + 7]`.

The finite verifier argument is formalized in `PCP.HarshaSudan.lemma6_promise`; this declaration
supplies the remaining transport between the `Fin (2^r)`/`Fin (2^a)` format and the bit-counted
`RandTape`/Boolean format while keeping the separate promise predicates.

The `O(2^{pa})` additive randomness is the cost of the verifier reading the `p` answers, each of
`a` bits, as a single table index; it is written here with an explicit constant `C`, as
`∃ C, ∀ n, …`. -/
theorem lemma414 (ε : ℝ) (hε : 0 < ε) (p : ℕ) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ (r a : ℕ → ℕ) (Instance : ℕ → Type)
        (Valid Invalid : ∀ n, Instance n → Prop),
        Nonempty (MIP p 1 γ r a Instance Valid Invalid) →
        ∃ r' : ℕ → ℕ,
          (∀ n : ℕ, (r' n : ℝ) ≤ (r n : ℝ) + C * (2 : ℝ) ^ (p * a n)) ∧
          Nonempty (PCPSys 1 (1 / 2 + ε) r' (fun _ => p + 7) Instance Valid Invalid) := by
  by_cases hp : 1 ≤ p
  · obtain ⟨γ₀, hγ₀, h6⟩ := PCP.HarshaSudan.lemma6_promise p hp ε hε
    let γ : ℝ := γ₀ / 2
    let C : ℝ := (p + 5 : ℕ)
    refine ⟨γ, C, ?_, ?_, ?_⟩
    · dsimp [γ]
      linarith
    · dsimp [C]
      positivity
    · intro r a Instance Valid Invalid hM
      obtain ⟨M⟩ := hM
      have hMpromise :
          Nonempty (PCP.HarshaSudan.MIPPromiseMembership p Instance Valid Invalid 1 γ₀ r a) := by
        refine ⟨promiseMIPOfAlmost M ?_⟩
        dsimp [γ]
        linarith
      obtain ⟨P⟩ := h6 Instance Valid Invalid r a hMpromise
      let r' : ℕ → ℕ := fun n => r n + PCP.HarshaSudan.innerBits p (a n)
      refine ⟨r', ?_, ⟨pcpsysOfSmallPromise P⟩⟩
      intro n
      have hbits := PCP.HarshaSudan.innerBits_le p (a n) hp
      have hbitsR :
          (PCP.HarshaSudan.innerBits p (a n) : ℝ) ≤
            (p + 5 : ℝ) * (2 : ℝ) ^ (p * a n) := by
        exact_mod_cast hbits
      dsimp [r', C]
      rw [Nat.cast_add]
      simpa [add_comm] using add_le_add_left hbitsR (r n : ℝ)
  · have hp0 : p = 0 := by omega
    subst p
    refine ⟨1 / 2 + ε, 5, by linarith, by norm_num, ?_⟩
    intro r a Instance Valid Invalid hM
    obtain ⟨M⟩ := hM
    refine ⟨r, ?_, ?_⟩
    · intro n
      norm_num
    · exact ⟨zeroPCPSysOfMIP M⟩

/-! ## The prover and query arithmetic of Theorem 4.15's proof

> The first part is obtained by starting with Corollary 4.6, and applying Lemma 4.13 **twice** to
> get a **9-prover** MIP system … Applying Lemma 4.14 to this 9-prover proof system gives the
> desired **16-bit** PCP. For the second part, we start with Corollary 4.7 and apply Lemma 4.13
> **thrice**, obtaining a **12-prover** MIP system … Applying Lemma 4.14 gives the **19-bit** PCP.

Corollaries 4.6 and 4.7 both deliver `p = 3`; Lemma 4.13 sends `p ↦ p + 3`; Lemma 4.14 sends
`p ↦ p + 7` queries. -/

/-- Two applications of Lemma 4.13 to a 3-prover system give 9 provers. -/
theorem nineProvers : 3 + 3 + 3 = 9 := by norm_num

/-- Three applications of Lemma 4.13 to a 3-prover system give 12 provers. -/
theorem twelveProvers : 3 + 3 + 3 + 3 = 12 := by norm_num

/-- Lemma 4.14 turns the 9-prover system into a 16-query PCP (Theorem 4.15, Part 1). -/
theorem sixteenQueries : 9 + 7 = 16 := by norm_num

/-- Lemma 4.14 turns the 12-prover system into a 19-query PCP (Theorem 4.15, Part 2), which is
Theorem 2.3's "19-query PCP system". -/
theorem nineteenQueries : 12 + 7 = 19 := by norm_num

/-! ## Theorem 4.15 -/

/-! ### Theorem 4.15 Part 2 — composed randomness bound

The three Lemma-4.13 answer recurrences have one more level than Part 1.  The first logarithm
of Corollary 4.7's `2^(O(sqrt(log n) log log n))` answer is on the
`sqrt(log n) log log n` scale; the next two logarithms reduce the three answer recurrences to
`log log log n` before Lemma 4.14's final `2^(12a₃)` term. -/
set_option maxHeartbeats 8000000 in
theorem theorem415_part2_randomness_endpoint
    (r₀ a₀ r₁ a₁ r₂ a₂ r₃ a₃ r₄ : ℕ → ℕ)
    (c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ C₄ A C₀ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃)
    (hC₄ : 0 < C₄) (hA : 0 < A) (hC₀ : 0 < C₀)
    (hr₀ : ∀ᶠ n : ℕ in Filter.atTop,
      (r₀ n : ℝ) ≤
        (2 + C₀ * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) *
          PCP.logInputSize n)
    (ha₀ : ∀ᶠ n : ℕ in Filter.atTop,
      (a₀ n : ℝ) ≤
        (2 : ℝ) ^ (A * PCP.BSVW03.sqrtLog n * Real.log (Real.log (n : ℝ))))
    (hr₁ : ∀ n : ℕ,
      (r₁ n : ℝ) ≤ (r₀ n : ℝ) + c₁ * Real.log ((a₀ n : ℝ) + 2))
    (ha₁ : ∀ n : ℕ,
      (a₁ n : ℝ) ≤ c₂ * (Real.log ((a₀ n : ℝ) + 2)) ^ c₃)
    (hr₂ : ∀ n : ℕ,
      (r₂ n : ℝ) ≤ (r₁ n : ℝ) + d₁ * Real.log ((a₁ n : ℝ) + 2))
    (ha₂ : ∀ n : ℕ,
      (a₂ n : ℝ) ≤ d₂ * (Real.log ((a₁ n : ℝ) + 2)) ^ d₃)
    (hr₃ : ∀ n : ℕ,
      (r₃ n : ℝ) ≤ (r₂ n : ℝ) + e₁ * Real.log ((a₂ n : ℝ) + 2))
    (ha₃ : ∀ n : ℕ,
      (a₃ n : ℝ) ≤ e₂ * (Real.log ((a₂ n : ℝ) + 2)) ^ e₃)
    (hr₄ : ∀ n : ℕ,
      (r₄ n : ℝ) ≤ (r₃ n : ℝ) + C₄ * (2 : ℝ) ^ (12 * a₃ n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (r₄ n : ℝ) ≤
        (2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) *
          PCP.logInputSize n := by
  let t : ℕ → ℝ := fun n => Real.log (n : ℝ)
  let u : ℕ → ℝ := fun n => Real.log (Real.log (n : ℝ))
  let v : ℕ → ℝ := fun n => Real.log (Real.log (Real.log (n : ℝ)))
  let s : ℕ → ℝ := fun n => PCP.BSVW03.sqrtLog n
  let L : ℕ → ℝ := fun n => PCP.logInputSize n
  let B₀ : ℝ := A + 2
  let Q₁ : ℝ := 3 * c₃
  let C₁ : ℝ := c₂ * B₀ ^ c₃
  let K₁ : ℝ := C₁ + 2
  let B₁ : ℝ := Real.log K₁ + Q₁
  let C₂ : ℝ := d₂ * B₁ ^ d₃
  let K₂ : ℝ := C₂ + 2
  let B₂ : ℝ := Real.log K₂ + d₃
  let C₃ : ℝ := e₂ * B₂ ^ e₃
  have hB₀ : 0 < B₀ := by
    dsimp [B₀]
    linarith
  have hQ₁ : 0 < Q₁ := by
    dsimp [Q₁]
    positivity
  have hC₁ : 0 < C₁ := by
    dsimp [C₁]
    positivity
  have hK₁ : 2 < K₁ := by
    dsimp [K₁]
    linarith
  have hlogK₁ : 0 < Real.log K₁ := Real.log_pos (by linarith [hK₁])
  have hB₁ : 0 < B₁ := by
    dsimp [B₁]
    linarith
  have hC₂ : 0 < C₂ := by
    dsimp [C₂]
    positivity
  have hK₂ : 2 < K₂ := by
    dsimp [K₂]
    linarith
  have hlogK₂ : 0 < Real.log K₂ := Real.log_pos (by linarith [hK₂])
  have hB₂ : 0 < B₂ := by
    dsimp [B₂]
    linarith
  have hC₃ : 0 < C₃ := by
    dsimp [C₃]
    positivity
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n :=
    Filter.eventually_ge_atTop 2
  have hL := corollary47_logInputSize_tendsto_atTop
  have hLone : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ L n := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    simpa [L] using hn
  have htPos : ∀ᶠ n : ℕ in Filter.atTop, 0 < t n := by
    filter_upwards [hnTwo] with n hn
    dsimp [t]
    exact Real.log_pos (by exact_mod_cast hn)
  have htOne : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ t n := by
    have htend : Filter.Tendsto t Filter.atTop Filter.atTop := by
      change Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ))
        Filter.atTop Filter.atTop
      exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact htend.eventually_ge_atTop 1
  have huOne : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ u n := by
    have h := corollary47_parameter_bounds
    filter_upwards [h] with n ⟨_, _, _, _, hn⟩
    simpa [u] using hn
  have hvOne : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ v n := by
    have h := _root_.PCP.HarshaSudan.logloglog_nat_tendsto_atTop.eventually_ge_atTop 1
    simpa [v] using h
  have hsSq : ∀ᶠ n : ℕ in Filter.atTop, s n ^ 2 = L n := by
    filter_upwards [hLone] with n hn
    dsimp [s, L, PCP.BSVW03.sqrtLog]
    exact Real.sq_sqrt (by positivity)
  have hsOne : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ s n := by
    filter_upwards [hsSq, hLone] with n hs hn
    have hsnonneg : 0 ≤ s n := by
      dsimp [s, PCP.BSVW03.sqrtLog]
      positivity
    nlinarith
  have hlogTwoPos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogTwoLe : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hSleTtwo : ∀ᶠ n : ℕ in Filter.atTop, s n ≤ t n ^ 2 := by
    have h := corollary47_parameter_bounds
    filter_upwards [h] with n ⟨_, hs, _, hm, _⟩
    have hs' : s n ≤ (corollary47Parameter n : ℝ) := by
      simpa [s] using hs
    have hm' : (corollary47Parameter n : ℝ) ≤ t n ^ 2 := by
      have : (corollary47Parameter n : ℝ) ≤
          (corollary47Parameter n : ℝ) + 2 := by linarith
      exact this.trans (by simpa [t] using hm)
    exact hs'.trans hm'
  have hUleT : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ t n := by
    filter_upwards [htPos] with n ht
    have h := Real.log_le_sub_one_of_pos ht
    dsimp [u, t]
    linarith
  have hSUleTthree : ∀ᶠ n : ℕ in Filter.atTop, s n * u n ≤ t n ^ (3 : ℝ) := by
    filter_upwards [hSleTtwo, hUleT, htPos, huOne] with n hs hu ht hun
    have hnat : s n * u n ≤ t n ^ (3 : ℕ) := by
      have hmul := mul_le_mul hs hu (by linarith : 0 ≤ u n)
        (by positivity : 0 ≤ t n ^ 2)
      calc
        s n * u n ≤ t n ^ 2 * t n := hmul
        _ = t n ^ (3 : ℕ) := by ring
    convert hnat using 1 <;> norm_num [Real.rpow_natCast]
  have hlogPow : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ (2 : ℝ) ^ y →
      Real.log (x + 2) ≤ y + 2 := by
    intro x y hx hy hxy
    have hpow1 : (2 : ℝ) ≤ (2 : ℝ) ^ (y + 1) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : (1 : ℝ) ≤ y + 1))
    have hpow2 : (2 : ℝ) ^ (y + 1) = 2 * (2 : ℝ) ^ y := by
      rw [Real.rpow_add (by norm_num)]
      ring
    have hpow3 : (2 : ℝ) ^ (y + 2) = 4 * (2 : ℝ) ^ y := by
      rw [Real.rpow_add (by norm_num)]
      ring
    have hsum : x + 2 ≤ (2 : ℝ) ^ (y + 2) := by
      rw [hpow3]
      have hnonneg : 0 ≤ (2 : ℝ) ^ y := by positivity
      nlinarith [hxy, hpow1, hpow2]
    have hlog := Real.log_le_log (by linarith : 0 < x + 2) hsum
    rw [Real.log_rpow (by norm_num)] at hlog
    have hmul := mul_le_mul_of_nonneg_right hlogTwoLe (by linarith : 0 ≤ y + 2)
    nlinarith
  have hlogMul : ∀ x C z q : ℝ, 0 ≤ x → 0 < C → 1 ≤ z → 0 ≤ q →
      x ≤ C * z ^ q →
        Real.log (x + 2) ≤ Real.log (C + 2) + q * Real.log z := by
    intro x C z q hx hC hz hq hxy
    have hzq : 1 ≤ z ^ q := Real.one_le_rpow hz hq
    have hsum : x + 2 ≤ (C + 2) * z ^ q := by
      have hCnonneg : 0 ≤ C := hC.le
      nlinarith
    have hlog := Real.log_le_log (by linarith : 0 < x + 2) hsum
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith)] at hlog
    exact hlog
  have hlogA₀ : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((a₀ n : ℝ) + 2) ≤ B₀ * (s n * u n) := by
    filter_upwards [ha₀, hsOne, huOne] with n ha hs hu
    have hnonneg : 0 ≤ A * s n * u n := by positivity
    have hlog := hlogPow (a₀ n) (A * s n * u n) (by positivity) hnonneg
      (by simpa [s, u] using ha)
    have hsu : 1 ≤ s n * u n := by
      have h := mul_le_mul hs hu (by norm_num : (0 : ℝ) ≤ 1)
        (by linarith : 0 ≤ s n)
      simpa using h
    calc
      Real.log ((a₀ n : ℝ) + 2) ≤ A * s n * u n + 2 := hlog
      _ ≤ (A + 2) * (s n * u n) := by nlinarith [hsu]
      _ = B₀ * (s n * u n) := by rfl
  have ha₁poly : ∀ᶠ n : ℕ in Filter.atTop,
      (a₁ n : ℝ) ≤ C₁ * (t n) ^ Q₁ := by
    filter_upwards [hlogA₀, hSUleTthree, hsOne, huOne, htPos] with n hlog hst hs hu ht
    have hbase : 0 ≤ Real.log ((a₀ n : ℝ) + 2) := by
      apply Real.log_nonneg
      have ha0nonneg : (0 : ℝ) ≤ (a₀ n : ℝ) := by positivity
      have : (1 : ℝ) ≤ (a₀ n : ℝ) + 2 := by linarith
      exact this
    have hpow := Real.rpow_le_rpow hbase hlog hc₃.le
    have hmul : (B₀ * (s n * u n)) ^ c₃ =
        B₀ ^ c₃ * (s n * u n) ^ c₃ := by
      rw [Real.mul_rpow hB₀.le (by positivity)]
    have hpowSU : (s n * u n) ^ c₃ ≤ (t n) ^ ((3 : ℝ) * c₃) := by
      calc
        (s n * u n) ^ c₃ ≤ (t n ^ (3 : ℝ)) ^ c₃ :=
          Real.rpow_le_rpow (by positivity) hst hc₃.le
        _ = (t n) ^ ((3 : ℝ) * c₃) := by
          rw [← Real.rpow_mul (by positivity)]
    calc
      (a₁ n : ℝ) ≤ c₂ * (B₀ * (s n * u n)) ^ c₃ :=
        (ha₁ n).trans (mul_le_mul_of_nonneg_left hpow hc₂.le)
      _ = C₁ * (s n * u n) ^ c₃ := by
        rw [hmul]
        dsimp [C₁]
        ring
      _ ≤ C₁ * (t n) ^ ((3 : ℝ) * c₃) :=
        mul_le_mul_of_nonneg_left hpowSU hC₁.le
      _ = C₁ * (t n) ^ Q₁ := by rfl
  have hlogA₁ : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((a₁ n : ℝ) + 2) ≤ B₁ * u n := by
    filter_upwards [ha₁poly, htOne, huOne] with n ha ht hu
    have hlog := hlogMul (a₁ n) C₁ (t n) Q₁ (by positivity) hC₁ ht hQ₁.le ha
    have hmul := mul_le_mul_of_nonneg_left hu hlogK₁.le
    calc
      Real.log ((a₁ n : ℝ) + 2) ≤ Real.log K₁ + Q₁ * Real.log (t n) := hlog
      _ = Real.log K₁ + Q₁ * u n := by rfl
      _ ≤ B₁ * u n := by
        dsimp [B₁]
        nlinarith
  have ha₂poly : ∀ᶠ n : ℕ in Filter.atTop,
      (a₂ n : ℝ) ≤ C₂ * (u n) ^ d₃ := by
    filter_upwards [hlogA₁, huOne] with n hlog hu
    have hbase : 0 ≤ Real.log ((a₁ n : ℝ) + 2) := by
      apply Real.log_nonneg
      have ha1nonneg : (0 : ℝ) ≤ (a₁ n : ℝ) := by positivity
      have : (1 : ℝ) ≤ (a₁ n : ℝ) + 2 := by linarith
      exact this
    have hpow := Real.rpow_le_rpow hbase hlog hd₃.le
    have hmul : (B₁ * u n) ^ d₃ = B₁ ^ d₃ * (u n) ^ d₃ := by
      rw [Real.mul_rpow hB₁.le (by positivity)]
    calc
      (a₂ n : ℝ) ≤ d₂ * (B₁ * u n) ^ d₃ :=
        (ha₂ n).trans (mul_le_mul_of_nonneg_left hpow hd₂.le)
      _ = C₂ * (u n) ^ d₃ := by
        rw [hmul]
        dsimp [C₂]
        ring
  have hlogA₂ : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((a₂ n : ℝ) + 2) ≤ B₂ * v n := by
    filter_upwards [ha₂poly, huOne, hvOne] with n ha hu hv
    have hlog := hlogMul (a₂ n) C₂ (u n) d₃ (by positivity) hC₂ hu hd₃.le ha
    have hmul := mul_le_mul_of_nonneg_left hv hlogK₂.le
    calc
      Real.log ((a₂ n : ℝ) + 2) ≤ Real.log K₂ + d₃ * Real.log (u n) := hlog
      _ = Real.log K₂ + d₃ * v n := by rfl
      _ ≤ B₂ * v n := by
        dsimp [B₂]
        nlinarith
  have ha₃poly : ∀ᶠ n : ℕ in Filter.atTop,
      (a₃ n : ℝ) ≤ C₃ * (v n) ^ e₃ := by
    filter_upwards [hlogA₂, hvOne] with n hlog hv
    have hbase : 0 ≤ Real.log ((a₂ n : ℝ) + 2) := by
      apply Real.log_nonneg
      have ha2nonneg : (0 : ℝ) ≤ (a₂ n : ℝ) := by positivity
      have : (1 : ℝ) ≤ (a₂ n : ℝ) + 2 := by linarith
      exact this
    have hpow := Real.rpow_le_rpow hbase hlog he₃.le
    have hmul : (B₂ * v n) ^ e₃ = B₂ ^ e₃ * (v n) ^ e₃ := by
      rw [Real.mul_rpow hB₂.le (by positivity)]
    calc
      (a₃ n : ℝ) ≤ e₂ * (B₂ * v n) ^ e₃ :=
        (ha₃ n).trans (mul_le_mul_of_nonneg_left hpow he₂.le)
      _ = C₃ * (v n) ^ e₃ := by
        rw [hmul]
        dsimp [C₃]
        ring
  have hExpDom : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (24 * C₃ * (v n) ^ e₃) ≤ t n := by
    have hLittle := PCP.HarshaSudan.pow_two_polyLogLogLog_isLittleO_log (24 * C₃) e₃
    have hBound := hLittle.bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hBound, htPos] with n hn ht
    have habs : |(2 : ℝ) ^ (24 * C₃ * (v n) ^ e₃)| ≤
        1 * |t n| := by
      simpa [Real.norm_eq_abs, v, t] using hn
    simpa [abs_of_pos (by positivity : (0 : ℝ) <
      (2 : ℝ) ^ (24 * C₃ * (v n) ^ e₃)), abs_of_pos ht] using habs
  have hExpSq : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 : ℝ) ^ (12 * a₃ n)) ^ 2 ≤ t n := by
    filter_upwards [ha₃poly, hExpDom] with n ha hdom
    have hexp : (24 : ℝ) * (a₃ n : ℝ) ≤ 24 * C₃ * (v n) ^ e₃ := by
      nlinarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hsq : ((2 : ℝ) ^ (12 * a₃ n)) ^ 2 =
        (2 : ℝ) ^ ((24 : ℝ) * (a₃ n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    calc
      ((2 : ℝ) ^ (12 * a₃ n)) ^ 2 =
          (2 : ℝ) ^ ((24 : ℝ) * (a₃ n : ℝ)) := hsq
      _ ≤ (2 : ℝ) ^ (24 * C₃ * (v n) ^ e₃) := hpow
      _ ≤ t n := hdom
  have hvLeU : ∀ᶠ n : ℕ in Filter.atTop, v n ≤ u n := by
    filter_upwards [huOne] with n hu
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < u n)
    dsimp [v]
    nlinarith
  have hTleL : ∀ᶠ n : ℕ in Filter.atTop, t n ≤ L n := by
    filter_upwards [htPos, hnTwo] with n ht hn
    have h := mul_le_mul_of_nonneg_right hlogTwoLe (le_of_lt ht)
    change t n ≤ PCP.logInputSize n
    rw [show PCP.logInputSize n = t n / Real.log 2 by
      simp [PCP.logInputSize, t, Nat.max_eq_left hn]]
    exact (le_div_iff₀ hlogTwoPos).2 (by simpa [mul_comm] using h)
  have hFinal : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (12 * a₃ n) ≤ s n * u n := by
    filter_upwards [hExpSq, hTleL, hsSq, hsOne, huOne] with n hsq htl hs hsOneN hu
    have hfnonneg : 0 ≤ (2 : ℝ) ^ (12 * a₃ n) := by positivity
    have hsnonneg : 0 ≤ s n := by linarith
    have hfs : (2 : ℝ) ^ (12 * a₃ n) ≤ s n := by
      nlinarith [hsq, htl, hs]
    exact hfs.trans (by
      have := mul_le_mul_of_nonneg_left hu hsnonneg
      simpa using this)
  let Ctarget : ℝ := C₀ + c₁ * B₀ + d₁ * B₁ + e₁ * B₂ + C₄
  have hCtarget : 0 < Ctarget := by
    dsimp [Ctarget]
    positivity
  refine ⟨Ctarget, hCtarget, ?_⟩
  have hsPos : ∀ᶠ n : ℕ in Filter.atTop, 0 < s n := by
    filter_upwards [hsOne] with n hn
    linarith
  filter_upwards [hr₀, hlogA₀, hlogA₁, hlogA₂, hFinal, hvLeU, hsOne, huOne,
    hsSq, hsPos, hLone] with n hr h0 h1 h2 hf hv hs hu hss hsp hLoneN
  have hterm₀ : c₁ * Real.log ((a₀ n : ℝ) + 2) ≤
      c₁ * B₀ * (s n * u n) :=
    by
      simpa [mul_assoc] using (mul_le_mul_of_nonneg_left h0 hc₁.le)
  have hsu : u n ≤ s n * u n := by
    have hunonneg : 0 ≤ u n := by linarith
    have := mul_le_mul_of_nonneg_right hs hunonneg
    simpa [one_mul] using this
  have hterm₁ : d₁ * Real.log ((a₁ n : ℝ) + 2) ≤
      d₁ * B₁ * (s n * u n) := by
    have h := mul_le_mul_of_nonneg_left h1 hd₁.le
    have h' := mul_le_mul_of_nonneg_left hsu (mul_nonneg hd₁.le hB₁.le)
    nlinarith
  have hvu : v n ≤ s n * u n := hv.trans hsu
  have hterm₂ : e₁ * Real.log ((a₂ n : ℝ) + 2) ≤
      e₁ * B₂ * (s n * u n) := by
    have h := mul_le_mul_of_nonneg_left h2 he₁.le
    have h' := mul_le_mul_of_nonneg_left hvu (mul_nonneg he₁.le hB₂.le)
    nlinarith
  have hterm₃ : C₄ * (2 : ℝ) ^ (12 * a₃ n) ≤ C₄ * (s n * u n) :=
    mul_le_mul_of_nonneg_left hf hC₄.le
  have hsum : (r₄ n : ℝ) ≤
      (r₀ n : ℝ) + (c₁ * B₀ + d₁ * B₁ + e₁ * B₂ + C₄) * (s n * u n) := by
    have hr4n := hr₄ n
    have hr3n := hr₃ n
    have hr2n := hr₂ n
    have hr1n := hr₁ n
    calc
      (r₄ n : ℝ) ≤ (r₃ n : ℝ) + C₄ * (2 : ℝ) ^ (12 * a₃ n) := hr4n
      _ ≤ (r₂ n : ℝ) + e₁ * Real.log ((a₂ n : ℝ) + 2) +
          C₄ * (2 : ℝ) ^ (12 * a₃ n) := by linarith
      _ ≤ (r₁ n : ℝ) + d₁ * Real.log ((a₁ n : ℝ) + 2) +
          e₁ * Real.log ((a₂ n : ℝ) + 2) +
          C₄ * (2 : ℝ) ^ (12 * a₃ n) := by linarith
      _ ≤ (r₀ n : ℝ) + c₁ * Real.log ((a₀ n : ℝ) + 2) +
          d₁ * Real.log ((a₁ n : ℝ) + 2) +
          e₁ * Real.log ((a₂ n : ℝ) + 2) +
          C₄ * (2 : ℝ) ^ (12 * a₃ n) := by linarith
      _ ≤ (r₀ n : ℝ) +
          (c₁ * B₀ + d₁ * B₁ + e₁ * B₂ + C₄) * (s n * u n) := by
        nlinarith [hterm₀, hterm₁, hterm₂, hterm₃]
  have hbase : (2 + C₀ * u n / s n) * L n =
      2 * L n + C₀ * (s n * u n) := by
    rw [← hss]
    field_simp
  have htarget : (2 + Ctarget * u n / s n) * L n =
      2 * L n + Ctarget * (s n * u n) := by
    rw [← hss]
    field_simp
  have hr' : (r₀ n : ℝ) ≤ (2 + C₀ * u n / s n) * L n := by
    simpa [u, s, L] using hr
  calc
      (r₄ n : ℝ) ≤ (r₀ n : ℝ) +
        (c₁ * B₀ + d₁ * B₁ + e₁ * B₂ + C₄) * (s n * u n) := hsum
    _ ≤ (2 + C₀ * u n / s n) * L n +
        (c₁ * B₀ + d₁ * B₁ + e₁ * B₂ + C₄) * (s n * u n) := by
      rw [hbase]
      linarith [hr']
    _ ≤ (2 + Ctarget * u n / s n) * L n := by
      rw [hbase, htarget]
      dsimp [Ctarget]
      ring_nf
      exact le_rfl

/-! ### Theorem 4.15 Part 1 — answer and exponential bound

This is the arithmetic step in the proof of Theorem 4.15: the two Lemma-4.13 answer
recurrences and Lemma 4.14's `2^(9a₂)` term are reduced to the `2^logLogNat n / logLogNat n`
scale. -/
set_option maxHeartbeats 4000000 in
theorem theorem415_part1_answer_endpoint
    (a₀ a₁ a₂ : ℕ → ℕ)
    (d₂ d₃ c₂ c₃ : ℝ) (A q : ℝ)
    (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hA : 0 < A) (hq : 0 < q)
    (ha₀ : ∀ᶠ n : ℕ in Filter.atTop,
      (a₀ n : ℝ) ≤ (2 : ℝ) ^ (A * (Real.log (Real.log n) + 2) ^ q))
    (ha₁ : ∀ n : ℕ,
      (a₁ n : ℝ) ≤ d₂ * (Real.log ((a₀ n : ℝ) + 2)) ^ d₃)
    (ha₂ : ∀ n : ℕ,
      (a₂ n : ℝ) ≤ c₂ * (Real.log ((a₁ n : ℝ) + 2)) ^ c₃) :
    ∃ B₀ Blog δ : ℝ, 0 < B₀ ∧ 0 < Blog ∧ 0 < δ ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        Real.log ((a₀ n : ℝ) + 2) ≤ B₀ * ((logLogNat n : ℝ) + 2) ^ q) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        Real.log ((a₁ n : ℝ) + 2) ≤ Blog * ((logLogNat n : ℝ) + 2) ^ δ) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (2 : ℝ) ^ (9 * a₂ n) ≤
          (2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) := by
  let K : ℕ → ℝ := fun n => (logLogNat n : ℝ) + 2
  let t : ℕ → ℝ := fun n => Real.log (Real.log (n : ℝ))
  have hk : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ logLogNat n :=
    tendsto_logLogNat_atTop.eventually (Filter.eventually_ge_atTop 2)
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < t n := by
    filter_upwards [hlog.eventually_gt_atTop 1] with n hn
    exact Real.log_pos hn
  have hn : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  have hlogLogNat : ∀ᶠ n : ℕ in Filter.atTop, t n ≤ 2 * (logLogNat n : ℝ) := by
    filter_upwards [hk, Filter.eventually_ge_atTop (2 : ℕ)] with n hkn hnn
    let k : ℕ := logLogNat n
    have hk2 : 2 ≤ k := by simpa [k] using hkn
    have hnatlog_lt : Nat.log 2 n < 2 ^ (k + 1) := by
      simpa [k, logLogNat] using
        (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 n))
    have hn_pow : n < 2 ^ (2 ^ (k + 2)) := by
      have hpow0 : n < 2 ^ (Nat.log 2 n + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have hexp : Nat.log 2 n + 1 ≤ 2 ^ (k + 2) := by
        have hsmall : 2 ^ (k + 1) + 1 ≤ 2 ^ (k + 2) := by
          have hpowone : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          calc
            2 ^ (k + 1) + 1 ≤ 2 ^ (k + 1) + 2 ^ (k + 1) :=
              Nat.add_le_add_left hpowone _
            _ = 2 ^ (k + 2) := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
              ring
        omega
      exact lt_of_lt_of_le hpow0
        (Nat.pow_le_pow_right (by norm_num : 2 > 0) hexp)
    have hn_pow_real : (n : ℝ) < (2 : ℝ) ^ (2 ^ (k + 2)) := by
      exact_mod_cast hn_pow
    have hnpos : 0 < (n : ℝ) := by positivity
    have hpowpos : 0 < (2 : ℝ) ^ (2 ^ (k + 2)) := by positivity
    have hlogn : Real.log (n : ℝ) <
        ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 := by
      have hmono := Real.strictMonoOn_log
        (show (n : ℝ) ∈ Set.Ioi 0 from hnpos)
        (show (2 : ℝ) ^ (2 ^ (k + 2)) ∈ Set.Ioi 0 from hpowpos)
        hn_pow_real
      rw [Real.log_pow] at hmono
      exact hmono
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlognpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hnn)
    have hboundpos : 0 < ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 := by positivity
    have hloglog : t n <
        Real.log (((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2) := by
      exact Real.strictMonoOn_log
        (show Real.log (n : ℝ) ∈ Set.Ioi 0 from hlognpos)
        (show ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 ∈ Set.Ioi 0 from hboundpos)
        hlogn
    rw [Real.log_mul (by positivity) (ne_of_gt hlog2pos)] at hloglog
    have hpowlog : Real.log ((2 ^ (k + 2) : ℕ) : ℝ) =
        ((k : ℝ) + 2) * Real.log 2 := by
      simp only [Nat.cast_pow]
      rw [Real.log_pow]
      push_cast
      ring
    rw [hpowlog] at hloglog
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    have hloglog2le : Real.log (Real.log 2) ≤ 0 :=
      Real.log_nonpos (le_of_lt hlog2pos) hlog2le
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith
  let E : ℝ := A * (2 : ℝ) ^ q
  let B₀ : ℝ := E + 2
  have hE : 0 < E := by
    simp only [E]
    positivity
  have hB₀ : 0 < B₀ := by
    simp only [B₀]
    linarith
  have hlogA₀ : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((a₀ n : ℝ) + 2) ≤ B₀ * (K n) ^ q := by
    filter_upwards [ha₀, hlogLogNat, hk, htpos, hn] with n ha hupper hkn htp hnn
    have hKone : (1 : ℝ) ≤ K n := by
      dsimp [K]
      have hkR : (0 : ℝ) ≤ (logLogNat n : ℝ) := by positivity
      linarith
    have htK : t n + 2 ≤ 2 * K n := by
      dsimp [K]
      linarith [hupper]
    have hpow : (t n + 2) ^ q ≤ (2 * K n) ^ q := by
      apply Real.rpow_le_rpow (by linarith) htK (le_of_lt hq)
    have hpow' : (2 * K n) ^ q = (2 : ℝ) ^ q * (K n) ^ q := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hexp : A * (t n + 2) ^ q ≤ E * (K n) ^ q := by
      calc
        A * (t n + 2) ^ q ≤ A * (2 * K n) ^ q :=
          mul_le_mul_of_nonneg_left hpow hA.le
        _ = E * (K n) ^ q := by
          rw [hpow']
          simp only [E]
          ring
    have hxpow : (a₀ n : ℝ) ≤ (2 : ℝ) ^ (E * (K n) ^ q) := by
      calc
        (a₀ n : ℝ) ≤ (2 : ℝ) ^ (A * (t n + 2) ^ q) := by simpa [t] using ha
        _ ≤ (2 : ℝ) ^ (E * (K n) ^ q) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hKq : 1 ≤ (K n) ^ q := Real.one_le_rpow hKone (le_of_lt hq)
    have hEq : 0 ≤ E * (K n) ^ q := by positivity
    have hpow1 : (2 : ℝ) ≤ (2 : ℝ) ^ (E * (K n) ^ q + 1) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show (1 : ℝ) ≤ E * (K n) ^ q + 1 by linarith))
    have hsum : (a₀ n : ℝ) + 2 ≤ (2 : ℝ) ^ (E * (K n) ^ q + 2) := by
      have hpow2 : (2 : ℝ) ^ (E * (K n) ^ q + 1) =
          2 * (2 : ℝ) ^ (E * (K n) ^ q) := by
        rw [Real.rpow_add (by norm_num)]
        ring
      have hpow3 : (2 : ℝ) ^ (E * (K n) ^ q + 2) =
          4 * (2 : ℝ) ^ (E * (K n) ^ q) := by
        rw [Real.rpow_add (by norm_num)]
        ring
      rw [hpow3]
      nlinarith [hxpow, hpow1, hpow2]
    have hlog := Real.log_le_log (by positivity : 0 < (a₀ n : ℝ) + 2) hsum
    rw [Real.log_rpow (by norm_num)] at hlog
    have hlogtwo : Real.log 2 ≤ (1 : ℝ) := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    nlinarith [hlog, hKq]
  let Q : ℝ := q * d₃
  let B₁ : ℝ := d₂ * B₀ ^ d₃
  have hQ : 0 < Q := by
    simp only [Q]
    positivity
  have hB₁ : 0 < B₁ := by
    simp only [B₁]
    positivity
  have ha₁poly : ∀ᶠ n : ℕ in Filter.atTop,
      (a₁ n : ℝ) ≤ B₁ * (K n) ^ Q := by
    filter_upwards [hlogA₀] with n hlogA₀n
    have hlognonneg : 0 ≤ Real.log ((a₀ n : ℝ) + 2) := by
      apply Real.log_nonneg
      have ha0nonneg : (0 : ℝ) ≤ (a₀ n : ℝ) := by positivity
      have : (1 : ℝ) ≤ (a₀ n : ℝ) + 2 := by linarith
      exact this
    have hpow := Real.rpow_le_rpow hlognonneg hlogA₀n (le_of_lt hd₃)
    have hmul : (B₀ * (K n) ^ q) ^ d₃ =
        B₀ ^ d₃ * ((K n) ^ q) ^ d₃ := by
      rw [Real.mul_rpow (le_of_lt hB₀) (by positivity)]
    have hpow' : ((K n) ^ q) ^ d₃ = (K n) ^ (q * d₃) := by
      rw [← Real.rpow_mul (by positivity)]
    calc
      (a₁ n : ℝ) ≤ d₂ * (B₀ * (K n) ^ q) ^ d₃ := by
        exact (ha₁ n).trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hd₂))
      _ = B₁ * (K n) ^ Q := by
        rw [hmul, hpow']
        simp only [B₁, Q]
        ring
  let δ : ℝ := 1 / (2 * c₃)
  let Blog : ℝ := Q + 1
  have hδ : 0 < δ := by
    simp only [δ]
    positivity
  have hBlog : 0 < Blog := by
    simp only [Blog]
    linarith
  have hK_tendsto : Filter.Tendsto K Filter.atTop Filter.atTop := by
    have hkR : Filter.Tendsto (fun n : ℕ => (logLogNat n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_logLogNat_atTop
    have hc : Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds 2) :=
      tendsto_const_nhds
    simpa [K] using hkR.atTop_add hc
  have hlogK : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (K n) ≤ (K n) ^ δ := by
    have hLittle := (isLittleO_log_rpow_atTop (r := δ) hδ).comp_tendsto hK_tendsto
    have hBound := hLittle.bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hBound] with n hnBound
    have hKone : (1 : ℝ) ≤ K n := by
      dsimp [K]
      have hkR : (0 : ℝ) ≤ (logLogNat n : ℝ) := by positivity
      linarith
    have hlognonneg : 0 ≤ Real.log (K n) := Real.log_nonneg hKone
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg hlognonneg,
      abs_of_pos (by positivity : 0 < (K n) ^ δ), one_mul] using hnBound
  have hKδ_tendsto : Filter.Tendsto (fun n : ℕ => (K n) ^ δ)
      Filter.atTop Filter.atTop := (tendsto_rpow_atTop hδ).comp hK_tendsto
  have hlogBlog : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (B₁ + 2) ≤ (K n) ^ δ := hKδ_tendsto.eventually_ge_atTop _
  have hlogA₁ : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((a₁ n : ℝ) + 2) ≤ Blog * (K n) ^ δ := by
    filter_upwards [ha₁poly, hlogK, hlogBlog] with n ha₁n hlogKn hlogBn
    have hKqone : 1 ≤ (K n) ^ Q := Real.one_le_rpow (by
      dsimp [K]
      have hkR : (0 : ℝ) ≤ (logLogNat n : ℝ) := by positivity
      linarith) (le_of_lt hQ)
    have hsum : (a₁ n : ℝ) + 2 ≤ (B₁ + 2) * (K n) ^ Q := by
      nlinarith [ha₁n, hKqone]
    have hKpos : 0 < K n := by positivity
    have hBpos : 0 < B₁ + 2 := by linarith
    have hKpowpos : 0 < (K n) ^ Q := Real.rpow_pos_of_pos hKpos _
    have hlogmul := Real.log_mul (ne_of_gt hBpos) (ne_of_gt hKpowpos)
    have hQnonneg : 0 ≤ Q := hQ.le
    have hlogle := Real.log_le_log (by positivity : 0 < (a₁ n : ℝ) + 2) hsum
    rw [hlogmul, Real.log_rpow hKpos Q] at hlogle
    have hmul := mul_le_mul_of_nonneg_left hlogKn hQnonneg
    nlinarith
  have hδc : δ * c₃ = 1 / 2 := by
    simp only [δ]
    field_simp
  let B₂ : ℝ := c₂ * Blog ^ c₃
  have hB₂ : 0 < B₂ := by
    simp only [B₂]
    positivity
  have ha₂sqrt : ∀ᶠ n : ℕ in Filter.atTop,
      (a₂ n : ℝ) ≤ B₂ * (K n) ^ (1 / 2 : ℝ) := by
    filter_upwards [hlogA₁] with n hlogA₁n
    have hlognonneg : 0 ≤ Real.log ((a₁ n : ℝ) + 2) := by
      apply Real.log_nonneg
      have a1nonneg : (0 : ℝ) ≤ (a₁ n : ℝ) := by positivity
      have : (1 : ℝ) ≤ (a₁ n : ℝ) + 2 := by linarith
      exact this
    have hpow := Real.rpow_le_rpow hlognonneg hlogA₁n (le_of_lt hc₃)
    have hmul : (Blog * (K n) ^ δ) ^ c₃ =
        Blog ^ c₃ * ((K n) ^ δ) ^ c₃ := by
      rw [Real.mul_rpow (le_of_lt hBlog) (by positivity)]
    have hpow' : ((K n) ^ δ) ^ c₃ = (K n) ^ (δ * c₃) := by
      rw [← Real.rpow_mul (by positivity)]
    calc
      (a₂ n : ℝ) ≤ c₂ * (Blog * (K n) ^ δ) ^ c₃ := by
        exact (ha₂ n).trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hc₂))
      _ = B₂ * (K n) ^ (1 / 2 : ℝ) := by
        rw [hmul, hpow', hδc]
        simp only [B₂]
        ring
  have hroot : ∀ᶠ k : ℕ in Filter.atTop,
      9 * B₂ * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (k : ℝ) / 2 := by
    let D : ℝ := (18 * B₂) ^ 2
    have hD : 0 < D := by
      simp only [D]
      positivity
    have hLarge : ∀ᶠ k : ℕ in Filter.atTop,
        max 2 (Nat.ceil (2 * D)) ≤ k := Filter.eventually_ge_atTop _
    filter_upwards [hLarge] with k hkLarge
    have hk2 : (2 : ℝ) ≤ k := by
      have hk2n : (2 : ℕ) ≤ k := le_trans (Nat.le_max_left _ _) hkLarge
      exact_mod_cast hk2n
    have hkD : 2 * D ≤ (k : ℝ) := by
      have hkn : Nat.ceil (2 * D) ≤ k := le_trans (Nat.le_max_right _ _) hkLarge
      have hceil : 2 * D ≤ (Nat.ceil (2 * D) : ℝ) := by
        exact_mod_cast (Nat.le_ceil (2 * D))
      exact hceil.trans (by exact_mod_cast hkn)
    have hKle : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by linarith
    have hDK : D * ((k : ℝ) + 2) ≤ (k : ℝ) ^ 2 := by
      have h1 : D * ((k : ℝ) + 2) ≤ D * (2 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hKle hD.le
      nlinarith [h1, hkD]
    have heq : ((k : ℝ) / (18 * B₂)) ^ 2 = (k : ℝ) ^ 2 / D := by
      simp only [D, div_pow]
    have hsq : (k : ℝ) + 2 ≤ ((k : ℝ) / (18 * B₂)) ^ 2 := by
      rw [heq]
      apply (le_div_iff₀ hD).2
      nlinarith [hDK]
    have hroot' : Real.sqrt ((k : ℝ) + 2) ≤ (k : ℝ) / (18 * B₂) := by
      apply (Real.sqrt_le_left (by positivity)).2
      exact hsq
    rw [Real.sqrt_eq_rpow] at hroot'
    calc
      9 * B₂ * ((k : ℝ) + 2) ^ (1 / 2 : ℝ) ≤
          9 * B₂ * ((k : ℝ) / (18 * B₂)) :=
        mul_le_mul_of_nonneg_left hroot' (by positivity)
      _ = (k : ℝ) / 2 := by
        field_simp
        ring
  have hrootN := tendsto_logLogNat_atTop.eventually hroot
  have hexpN : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (9 * a₂ n) ≤ (2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ) := by
    have hdom : ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ k := by
      have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hLittle := (isLittleO_exp_mul_rpow_of_lt (1 : ℝ)
          (a := Real.log 2 / 2) (b := Real.log 2) (by linarith)).comp_tendsto
            (tendsto_natCast_atTop_atTop (R := ℝ))
      have hBound := hLittle.bound (by norm_num : (0 : ℝ) < 1)
      filter_upwards [hBound] with k hk
      simp only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 2)),
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)),
        abs_of_pos (Real.exp_pos (Real.log 2 * (k : ℝ)))] at hk
      have hhalf : Real.exp (Real.log 2 / 2 * (k : ℝ)) =
          (2 : ℝ) ^ ((k : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        congr 1
        ring
      have hexp : (2 : ℝ) ^ k = Real.exp (Real.log 2 * (k : ℝ)) := by
        calc
          (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]
          _ = Real.exp (Real.log 2 * (k : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num)]
      rw [hhalf, ← hexp] at hk
      rw [abs_mul] at hk
      norm_num at hk
      simp only [abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / 2))] at hk
      simpa [mul_comm] using hk
    have hdomN := tendsto_logLogNat_atTop.eventually hdom
    filter_upwards [ha₂sqrt, hrootN, hdomN, hk, hn] with n ha₂n hrootN hdom hk hn
    have hkpos : 0 < (logLogNat n : ℝ) := by
      exact_mod_cast (show 0 < logLogNat n by omega)
    have hA₂ : 9 * (a₂ n : ℝ) ≤ (logLogNat n : ℝ) / 2 := by
      nlinarith [ha₂n, hrootN]
    have hpow : (2 : ℝ) ^ (9 * a₂ n) ≤
        (2 : ℝ) ^ ((logLogNat n : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      simpa [Nat.cast_mul] using hA₂
    apply (le_div_iff₀ hkpos).2
    have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hkpos)
    simpa [mul_comm] using hmul.trans hdom
  refine ⟨B₀, Blog, δ, hB₀, hBlog, hδ, hlogA₀, hlogA₁, hexpN⟩

/-! ### Theorem 4.15 Part 1 — composed randomness bound

This combines the two Lemma-4.13 randomness increments and Lemma 4.14's final term with the
corrected `2 + 1/logLogNat n` bound of Corollary 4.6. -/
set_option maxHeartbeats 4000000 in
theorem theorem415_part1_randomness_endpoint
    (r₀ a₀ r₁ a₁ r₂ a₂ r₃ : ℕ → ℕ)
    (d₁ c₁ C₄ C₀ q B₀ Blog δ : ℝ)
    (hd₁ : 0 < d₁) (hc₁ : 0 < c₁) (hC₄ : 0 < C₄) (hq : 0 < q)
    (hC₀ : 0 < C₀) (hB₀ : 0 < B₀) (hBlog : 0 < Blog) (hδ : 0 < δ)
    (hr₀ : ∀ᶠ n : ℕ in Filter.atTop,
      (r₀ n : ℝ) ≤
        (2 + C₀ / ((max 1 (logLogNat n) : ℕ) : ℝ)) * PCP.logInputSize n)
    (hr₁ : ∀ n : ℕ,
      (r₁ n : ℝ) ≤ (r₀ n : ℝ) + d₁ * Real.log ((a₀ n : ℝ) + 2))
    (hr₂ : ∀ n : ℕ,
      (r₂ n : ℝ) ≤ (r₁ n : ℝ) + c₁ * Real.log ((a₁ n : ℝ) + 2))
    (hr₃ : ∀ n : ℕ,
      (r₃ n : ℝ) ≤ (r₂ n : ℝ) + C₄ * (2 : ℝ) ^ (9 * a₂ n))
    (hlogA₀ : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((a₀ n : ℝ) + 2) ≤ B₀ * ((logLogNat n : ℝ) + 2) ^ q)
    (hlogA₁ : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((a₁ n : ℝ) + 2) ≤ Blog * ((logLogNat n : ℝ) + 2) ^ δ)
    (hexpN : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (9 * a₂ n) ≤
        (2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (r₃ n : ℝ) ≤
        (2 + C / Real.log (Real.log n)) * PCP.logInputSize n := by
  let K : ℕ → ℝ := fun n => (logLogNat n : ℝ) + 2
  let t : ℕ → ℝ := fun n => Real.log (Real.log (n : ℝ))
  have hk : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ logLogNat n :=
    tendsto_logLogNat_atTop.eventually (Filter.eventually_ge_atTop 2)
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < t n := by
    filter_upwards [hlog.eventually_gt_atTop 1] with n hn
    exact Real.log_pos hn
  have hn : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  have hlogLogNat : ∀ᶠ n : ℕ in Filter.atTop, t n ≤ 2 * (logLogNat n : ℝ) := by
    filter_upwards [hk, Filter.eventually_ge_atTop (2 : ℕ)] with n hkn hnn
    let k : ℕ := logLogNat n
    have hk2 : 2 ≤ k := by simpa [k] using hkn
    have hnatlog_lt : Nat.log 2 n < 2 ^ (k + 1) := by
      simpa [k, logLogNat] using
        (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 n))
    have hn_pow : n < 2 ^ (2 ^ (k + 2)) := by
      have hpow0 : n < 2 ^ (Nat.log 2 n + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have hexp : Nat.log 2 n + 1 ≤ 2 ^ (k + 2) := by
        have hsmall : 2 ^ (k + 1) + 1 ≤ 2 ^ (k + 2) := by
          have hpowone : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          calc
            2 ^ (k + 1) + 1 ≤ 2 ^ (k + 1) + 2 ^ (k + 1) :=
              Nat.add_le_add_left hpowone _
            _ = 2 ^ (k + 2) := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
              ring
        omega
      exact lt_of_lt_of_le hpow0
        (Nat.pow_le_pow_right (by norm_num : 2 > 0) hexp)
    have hn_pow_real : (n : ℝ) < (2 : ℝ) ^ (2 ^ (k + 2)) := by
      exact_mod_cast hn_pow
    have hnpos : 0 < (n : ℝ) := by positivity
    have hpowpos : 0 < (2 : ℝ) ^ (2 ^ (k + 2)) := by positivity
    have hlogn : Real.log (n : ℝ) <
        ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 := by
      have hmono := Real.strictMonoOn_log
        (show (n : ℝ) ∈ Set.Ioi 0 from hnpos)
        (show (2 : ℝ) ^ (2 ^ (k + 2)) ∈ Set.Ioi 0 from hpowpos)
        hn_pow_real
      rw [Real.log_pow] at hmono
      exact hmono
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlognpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hnn)
    have hboundpos : 0 < ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 := by positivity
    have hloglog : t n <
        Real.log (((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2) := by
      exact Real.strictMonoOn_log
        (show Real.log (n : ℝ) ∈ Set.Ioi 0 from hlognpos)
        (show ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 ∈ Set.Ioi 0 from hboundpos)
        hlogn
    rw [Real.log_mul (by positivity) (ne_of_gt hlog2pos)] at hloglog
    have hpowlog : Real.log ((2 ^ (k + 2) : ℕ) : ℝ) =
        ((k : ℝ) + 2) * Real.log 2 := by
      simp only [Nat.cast_pow]
      rw [Real.log_pow]
      push_cast
      ring
    rw [hpowlog] at hloglog
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    have hloglog2le : Real.log (Real.log 2) ≤ 0 :=
      Real.log_nonpos (le_of_lt hlog2pos) hlog2le
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith
  have hfrac : ∀ᶠ n : ℕ in Filter.atTop,
      1 / (logLogNat n : ℝ) ≤ 2 / t n := by
    filter_upwards [hlogLogNat, hk, htpos] with n hupper hkn htp
    have hkpos : 0 < (logLogNat n : ℝ) := by
      exact_mod_cast (show 0 < logLogNat n by omega)
    apply (div_le_div_iff₀ hkpos htp).2
    simpa [t] using hupper
  have hpolyDiv : ∀ (P q : ℝ), 0 < P → 0 < q →
      ∀ᶠ k : ℕ in Filter.atTop,
        P * ((k : ℝ) + 2) ^ q ≤ (2 : ℝ) ^ k / (k : ℝ) := by
    intro P q hP hq
    have hdom := eventually_const_mul_rpow_le_two_pow P (q + 1) hP (by linarith)
    filter_upwards [hdom, Filter.eventually_ge_atTop (2 : ℕ)] with k hdom hk
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    let Kk : ℝ := (k : ℝ) + 2
    have hKpos : 0 < Kk := by dsimp [Kk]; positivity
    have hKle : (k : ℝ) ≤ Kk := by dsimp [Kk]; linarith
    have hpow : Kk ^ q * (k : ℝ) ≤ Kk ^ (q + 1) := by
      rw [Real.rpow_add hKpos]
      have hKle' : (k : ℝ) ≤ Kk ^ (1 : ℝ) := by simpa [Real.rpow_one] using hKle
      exact mul_le_mul_of_nonneg_left hKle' (Real.rpow_nonneg hKpos.le q)
    apply (le_div_iff₀ hkpos).2
    calc
      P * ((k : ℝ) + 2) ^ q * (k : ℝ) = P * (Kk ^ q * (k : ℝ)) := by ring
      _ ≤ P * Kk ^ (q + 1) := mul_le_mul_of_nonneg_left hpow hP.le
      _ ≤ (2 : ℝ) ^ k := by simpa [Kk] using hdom
  let D : ℝ := max (max C₄ C₀) 1
  have hD : 1 ≤ D := by exact le_max_right _ _
  have hCD : C₄ ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hC₀D : C₀ ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  let Ctarget : ℝ := 8 * D
  have hCtarget : 0 < Ctarget := by simp only [Ctarget]; positivity
  refine ⟨Ctarget, hCtarget, ?_⟩
  have hterm₀ := hpolyDiv (d₁ * B₀) q (by positivity) hq
  have hterm₁ := hpolyDiv (c₁ * Blog) δ (by positivity) hδ
  have hterm₀N := tendsto_logLogNat_atTop.eventually hterm₀
  have hterm₁N := tendsto_logLogNat_atTop.eventually hterm₁
  filter_upwards [hr₀, hlogA₀, hlogA₁, hterm₀N, hterm₁N, hexpN, hfrac, hk, htpos, hn]
    with n hr₀n hlogA₀n hlogA₁n hterm₀n hterm₁n hexpn hfracn hkn htn hnn
  have hkpos : 0 < (logLogNat n : ℝ) := by
    exact_mod_cast (show 0 < logLogNat n by omega)
  have hL : (0 : ℝ) ≤ PCP.logInputSize n := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ logLogNat n := by positivity
    exact hpow.le.trans (two_pow_logLogNat_le_logInputSize hnn)
  have hLdiv : (2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ) ≤
      PCP.logInputSize n / (logLogNat n : ℝ) :=
    div_le_div_of_nonneg_right (two_pow_logLogNat_le_logInputSize hnn) hkpos.le
  have hterm₀' : d₁ * Real.log ((a₀ n : ℝ) + 2) ≤
      (2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlogA₀n hd₁.le
    exact this.trans (by simpa [K, mul_assoc, mul_comm, mul_left_comm] using hterm₀n)
  have hterm₁' : c₁ * Real.log ((a₁ n : ℝ) + 2) ≤
      (2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlogA₁n hc₁.le
    exact this.trans (by simpa [K, mul_assoc, mul_comm, mul_left_comm] using hterm₁n)
  have hterm₂' : C₄ * (2 : ℝ) ^ (9 * a₂ n) ≤
      D * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) := by
    have hpow := mul_le_mul_of_nonneg_left hexpn hC₄.le
    have hratio : 0 ≤ (2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ) := by positivity
    have hCDpow := mul_le_mul_of_nonneg_right hCD hratio
    exact hpow.trans hCDpow
  have hsum : (r₃ n : ℝ) ≤
      (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
        (2 + D) * (PCP.logInputSize n / (logLogNat n : ℝ)) := by
    have hr₂n := hr₂ n
    have hr₁n := hr₁ n
    have hr₃n := hr₃ n
    have hr₀n' := hr₀n
    simp only [max_eq_right (show 1 ≤ logLogNat n by omega)] at hr₀n'
    calc
      (r₃ n : ℝ) ≤ (r₂ n : ℝ) + C₄ * (2 : ℝ) ^ (9 * a₂ n) := hr₃n
      _ ≤ (r₁ n : ℝ) + c₁ * Real.log ((a₁ n : ℝ) + 2) +
          C₄ * (2 : ℝ) ^ (9 * a₂ n) := by linarith
      _ ≤ (r₀ n : ℝ) + d₁ * Real.log ((a₀ n : ℝ) + 2) +
          c₁ * Real.log ((a₁ n : ℝ) + 2) + C₄ * (2 : ℝ) ^ (9 * a₂ n) := by linarith
      _ ≤ (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
          2 * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) +
          D * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) := by
        have hterms := add_le_add hterm₀' (add_le_add hterm₁' hterm₂')
        calc
          _ = (r₀ n : ℝ) +
              (d₁ * Real.log ((a₀ n : ℝ) + 2) +
                (c₁ * Real.log ((a₁ n : ℝ) + 2) +
                  C₄ * (2 : ℝ) ^ (9 * a₂ n))) := by ring
          _ ≤ (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
              ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ) +
                ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ) +
                  D * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)))) := by
            exact add_le_add hr₀n' hterms
          _ = (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
              2 * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) +
              D * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) := by ring
      _ ≤ (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
          (2 + D) * (PCP.logInputSize n / (logLogNat n : ℝ)) := by
        have hR : (2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ) ≤
            PCP.logInputSize n / (logLogNat n : ℝ) := hLdiv
        have hDnonneg : (0 : ℝ) ≤ D := by linarith [hD]
        have hRmul := add_le_add
          (mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left hR hDnonneg)
        have hRmul' :
            2 * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) +
                D * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) ≤
              2 * (PCP.logInputSize n / (logLogNat n : ℝ)) +
                D * (PCP.logInputSize n / (logLogNat n : ℝ)) := hRmul
        calc
          (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
              2 * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) +
              D * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) =
            (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
              (2 * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ)) +
                D * ((2 : ℝ) ^ logLogNat n / (logLogNat n : ℝ))) := by ring
          _ ≤ (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
              (2 * (PCP.logInputSize n / (logLogNat n : ℝ)) +
                D * (PCP.logInputSize n / (logLogNat n : ℝ))) :=
            add_le_add (le_refl _) hRmul'
          _ = (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
              (2 + D) * (PCP.logInputSize n / (logLogNat n : ℝ)) := by ring
  have hfracL : (1 / (logLogNat n : ℝ)) * PCP.logInputSize n ≤
      (2 / t n) * PCP.logInputSize n :=
    mul_le_mul_of_nonneg_right hfracn hL
  have hfracLC : (C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n ≤
      (2 * C₀ / t n) * PCP.logInputSize n := by
    have h := mul_le_mul_of_nonneg_left hfracL hC₀.le
    calc
      (C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n =
          C₀ * ((1 / (logLogNat n : ℝ)) * PCP.logInputSize n) := by ring
      _ ≤ C₀ * ((2 / t n) * PCP.logInputSize n) := h
      _ = (2 * C₀ / t n) * PCP.logInputSize n := by ring
  have hsmall : (2 + D) * (PCP.logInputSize n / (logLogNat n : ℝ)) ≤
      (2 * (2 + D) / t n) * PCP.logInputSize n := by
    have hcoefD : 0 ≤ 2 + D := by linarith [hD]
    have h := mul_le_mul_of_nonneg_left hfracL hcoefD
    calc
      (2 + D) * (PCP.logInputSize n / (logLogNat n : ℝ)) =
          (2 + D) * ((1 / (logLogNat n : ℝ)) * PCP.logInputSize n) := by ring
      _ ≤ (2 + D) * ((2 / t n) * PCP.logInputSize n) := h
      _ = (2 * (2 + D) / t n) * PCP.logInputSize n := by ring
  calc
    (r₃ n : ℝ) ≤ (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n +
        (2 + D) * (PCP.logInputSize n / (logLogNat n : ℝ)) := hsum
    _ ≤ 2 * PCP.logInputSize n +
        (2 * C₀ / t n) * PCP.logInputSize n +
        (2 * (2 + D) / t n) * PCP.logInputSize n := by
      have hbase : (2 + C₀ / (logLogNat n : ℝ)) * PCP.logInputSize n ≤
          2 * PCP.logInputSize n +
            (2 * C₀ / t n) * PCP.logInputSize n := by
        nlinarith [hfracLC]
      exact add_le_add hbase hsmall
    _ ≤ (2 + Ctarget / t n) * PCP.logInputSize n := by
      dsimp [Ctarget]
      have ht : 0 < t n := htn
      have hcoeff : 2 * C₀ + 2 * (2 + D) ≤ 8 * D := by
        nlinarith [hD, hC₀D]
      have hfactor : 0 ≤ PCP.logInputSize n / t n :=
        div_nonneg hL ht.le
      have hcoeff' := mul_le_mul_of_nonneg_right hcoeff hfactor
      calc
        2 * PCP.logInputSize n +
            (2 * C₀ / t n) * PCP.logInputSize n +
            (2 * (2 + D) / t n) * PCP.logInputSize n =
          2 * PCP.logInputSize n +
            (2 * C₀ + 2 * (2 + D)) * (PCP.logInputSize n / t n) := by ring
        _ ≤ 2 * PCP.logInputSize n + 8 * D *
            (PCP.logInputSize n / t n) := add_le_add (le_refl _) hcoeff'
        _ = (2 + 8 * D / t n) * PCP.logInputSize n := by ring


/-- Convert Corollary 4.6's length bound, for `p(k) = max 1 k`, to Theorem 4.15's real-log form.

The comparison keeps the integer iterated logarithm until the final exponent comparison.  From
`n < 2^(2^(k+2))`, where `k = logLogNat n`, taking two real logarithms gives
`log(log n) ≤ 2k` once `k ≥ 2`; this is the only change of logarithm base needed here. -/
theorem theorem415_part1_length_endpoint (ell : ℕ → ℕ)
    (hEll : ∀ᶠ n : ℕ in Filter.atTop,
      (ell n : ℝ) ≤ (n : ℝ) ^
        (2 + 1 / ((max 1 (logLogNat n) : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (ell n : ℝ) ≤ (n : ℝ) ^ (2 + C / Real.log (Real.log n)) := by
  refine ⟨2, by norm_num, ?_⟩
  have hk : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ logLogNat n :=
    tendsto_logLogNat_atTop.eventually (Filter.eventually_ge_atTop 2)
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : ∀ᶠ n : ℕ in Filter.atTop, 0 < Real.log (Real.log (n : ℝ)) := by
    filter_upwards [hlog.eventually_gt_atTop 1] with n hn
    exact Real.log_pos hn
  have hn : ∀ᶠ n : ℕ in Filter.atTop, 1 < (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℕ)] with n hn
    exact_mod_cast hn
  have hlogLogNat : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Real.log (n : ℝ)) ≤ 2 * (logLogNat n : ℝ) := by
    filter_upwards [hk, Filter.eventually_ge_atTop (2 : ℕ)] with n hkn hnn
    let k : ℕ := logLogNat n
    have hk2 : 2 ≤ k := by simpa [k] using hkn
    have hn0 : n ≠ 0 := by omega
    have hnatlog_lt : Nat.log 2 n < 2 ^ (k + 1) := by
      simpa [k, logLogNat] using
        (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 n))
    have hn_pow : n < 2 ^ (2 ^ (k + 2)) := by
      have hpow0 : n < 2 ^ (Nat.log 2 n + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have hexp : Nat.log 2 n + 1 ≤ 2 ^ (k + 2) := by
        have hsmall : 2 ^ (k + 1) + 1 ≤ 2 ^ (k + 2) := by
          have hpowone : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          calc
            2 ^ (k + 1) + 1 ≤ 2 ^ (k + 1) + 2 ^ (k + 1) :=
              Nat.add_le_add_left hpowone _
            _ = 2 ^ (k + 2) := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
              ring
        omega
      exact lt_of_lt_of_le hpow0 (Nat.pow_le_pow_right (by norm_num : 2 > 0) hexp)
    have hn_pow_real : (n : ℝ) < (2 : ℝ) ^ (2 ^ (k + 2)) := by
      exact_mod_cast hn_pow
    have hnpos : 0 < (n : ℝ) := by positivity
    have hpowpos : 0 < (2 : ℝ) ^ (2 ^ (k + 2)) := by positivity
    have hlogn : Real.log (n : ℝ) <
        ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 := by
      have hmono := Real.strictMonoOn_log
        (show (n : ℝ) ∈ Set.Ioi 0 from hnpos)
        (show (2 : ℝ) ^ (2 ^ (k + 2)) ∈ Set.Ioi 0 from hpowpos)
        hn_pow_real
      rw [Real.log_pow] at hmono
      exact hmono
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlognpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hnn)
    have hboundpos : 0 < ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 := by positivity
    have hloglog : Real.log (Real.log (n : ℝ)) <
        Real.log (((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2) := by
      exact Real.strictMonoOn_log
        (show Real.log (n : ℝ) ∈ Set.Ioi 0 from hlognpos)
        (show ((2 ^ (k + 2) : ℕ) : ℝ) * Real.log 2 ∈ Set.Ioi 0 from hboundpos)
        hlogn
    rw [Real.log_mul (by positivity) (ne_of_gt hlog2pos)] at hloglog
    have hpowlog : Real.log ((2 ^ (k + 2) : ℕ) : ℝ) =
        ((k : ℝ) + 2) * Real.log 2 := by
      simp only [Nat.cast_pow]
      rw [Real.log_pow]
      push_cast
      ring
    rw [hpowlog] at hloglog
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    have hloglog2le : Real.log (Real.log 2) ≤ 0 :=
      Real.log_nonpos (le_of_lt hlog2pos) hlog2le
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    nlinarith
  filter_upwards [hEll, hlogLogNat, hk, hll, hn]
    with n hEll hloglog hk hloglogpos hn
  have hkpos : 0 < (logLogNat n : ℝ) := by
    exact_mod_cast (show 0 < logLogNat n by omega)
  have hfrac : (1 : ℝ) / (logLogNat n : ℝ) ≤
      2 / Real.log (Real.log (n : ℝ)) := by
    apply (div_le_div_iff₀ hkpos hloglogpos).2
    simpa using hloglog
  have hexp : (2 : ℝ) + 1 / ((max 1 (logLogNat n) : ℕ) : ℝ) ≤
      2 + 2 / Real.log (Real.log (n : ℝ)) := by
    rw [max_eq_right (by omega : 1 ≤ logLogNat n)]
    norm_num at hfrac ⊢
    linarith
  exact hEll.trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hn) hexp)

/-- **Corrected Theorem 4.15, Part 1**:

> For every `ε > 0`, SAT reduces extensionally, under `n^{2+O(1/log log n)}`-length preserving
> reductions to a promise problem `Π ∈ PCP_{1,½+ε}[(2 + O(1/log log n))·log n, 16]`.

The leading `2` is forced by the proper quadratic field extension in the A.2/A.4 construction
(`ERRATA.md` E47). The composition steps preserve that leading term.

The bounded Corollary-4.6 verifier is composed twice using `lemma413`
(`3 + 3 + 3 = 9`), then `lemma414` gives `9 + 7 = 16` bit queries. The source's
decision circuit has size at most `1000*a^6`, and the intermediate circuit bound is
kept for the second composition. The arithmetic is split into the answer/exponential bound
`theorem415_part1_answer_endpoint`, the composed randomness bound
`theorem415_part1_randomness_endpoint`, and the length conversion
`theorem415_part1_length_endpoint`; the proof combines those three steps and keeps the source
reduction. -/
theorem theorem415_part1 (ε : ℝ) (hε : 0 < ε) :
    ∃ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
      (instanceLength : ∀ n, Instance n → ℕ) (rand ell : ℕ → ℕ),
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
        (rand n : ℝ) ≤ (2 + C / Real.log (Real.log n)) * PCP.logInputSize n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
        (ell n : ℝ) ≤ (n : ℝ) ^ (2 + C / Real.log (Real.log n))) ∧
      Nonempty (PCPSys 1 (1 / 2 + ε) rand (fun _ => 16) Instance Valid Invalid) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ) Instance Valid Invalid
        instanceLength ell) := by
  classical
  let p : ℕ → ℕ := fun k => max 1 k
  have hp : ∀ k, 1 ≤ p k := by
    intro k
    exact le_max_left _ _
  have hpPoly : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ,
      (p k : ℝ) ≤ C * ((k : ℝ) + 2) ^ c := by
    refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
    intro k
    simp only [p, Real.rpow_one]
    by_cases hk : 1 ≤ k
    · rw [max_eq_right hk]
      norm_num
      linarith
    · have hk0 : k = 0 := by omega
      simp [hk0]
      norm_num
  obtain ⟨γ, C₄, hγ, hC₄, h₄⟩ := lemma414 ε hε 9
  obtain ⟨μ₂, ε₂, hμ₂, hμε₂, _, h₂⟩ := lemma413 γ hγ 6
  obtain ⟨μ₃, ε₃, hμ₃, hμε₃, _, h₁⟩ := lemma413 μ₂ hμ₂ 3
  obtain ⟨Instance, Valid, Invalid, instanceLength, r₀, a₀, ell, hr₀, ha₀, hEll₀,
      ⟨M, hansPos, hCircuit⟩, hRed⟩ :=
    corollary46 μ₃ hμ₃ p hp hpPoly
  have hCS := mipMembershipCube_of_frontierDecision M hμε₃
    (fun n => ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (hansPos n))⟩) 16
    (fun n => threeProverDecisionSize_le (a₀ n)) hCircuit
  obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, r₁, a₁, hr₁, ha₁, hM₁, size₁, hCS₁⟩ :=
    h₁ r₀ a₀ (fun n => 1000 * (a₀ n) ^ 6) Instance Valid Invalid ⟨M⟩ hCS
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, r₂, a₂, hr₂, ha₂, hM₂, _, _⟩ :=
    h₂ r₁ a₁ size₁ Instance Valid Invalid hM₁ (hCS₁ ε₂ hμε₂.le)
  have hM₂' : Nonempty (MIP 9 1 γ r₂ a₂ Instance Valid Invalid) := by
    simpa using hM₂
  obtain ⟨rand, hrand, hP⟩ := h₄ r₂ a₂ Instance Valid Invalid hM₂'
  obtain ⟨C₀, hC₀, hr₀'⟩ := hr₀
  obtain ⟨A, q, hA, hq, ha₀'⟩ := ha₀
  have hr₀'' : ∀ᶠ n : ℕ in Filter.atTop,
      (r₀ n : ℝ) ≤
        (2 + C₀ / ((max 1 (logLogNat n) : ℕ) : ℝ)) * PCP.logInputSize n := by
    simpa [p] using hr₀'
  have hEll₀' : ∀ᶠ n : ℕ in Filter.atTop,
      (ell n : ℝ) ≤ (n : ℝ) ^
        (2 + 1 / ((max 1 (logLogNat n) : ℕ) : ℝ)) := by
    simpa [p] using hEll₀
  obtain ⟨B₀, Blog, δ, hB₀, hBlog, hδ, hlogA₀, hlogA₁, hexpN⟩ :=
    theorem415_part1_answer_endpoint a₀ a₁ a₂ d₂ d₃ c₂ c₃ A q
      hd₂ hd₃ hc₂ hc₃ hA hq ha₀' ha₁ ha₂
  obtain ⟨Crand, hCrand, hrandBound⟩ :=
    theorem415_part1_randomness_endpoint r₀ a₀ r₁ a₁ r₂ a₂ rand
      d₁ c₁ C₄ C₀ q B₀ Blog δ hd₁ hc₁ hC₄ hq hC₀ hB₀ hBlog hδ hr₀'' hr₁ hr₂ hrand
      hlogA₀ hlogA₁ hexpN
  obtain ⟨Cell, hCell, hEllBound⟩ := theorem415_part1_length_endpoint ell hEll₀'
  exact ⟨Instance, Valid, Invalid, instanceLength, rand, ell,
    ⟨Crand, hCrand, hrandBound⟩, ⟨Cell, hCell, hEllBound⟩, hP, hRed⟩

/-- **Corrected Theorem 4.15, Part 2**: the construction yields
length `n^{2+O((log log n)/√log n)}` and randomness
`(2+O((log log n)/√log n))·log n`, with 19 queries.

There are two independent source defects. First, the printed length correction places `√log n`
in the numerator; E34 proves that expression superpolynomial and restores the denominator.
Second, the proper A.2/A.4 field extension forces the leading coefficient `2`, rather than the
paper's `1` (E47). Lemmas 4.13 and 4.14 preserve that leading term while adding only the displayed
lower-order correction.

The 19 queries and the composition chain come from the `lemma413`/`lemma414` compositions
(`3 + 3 + 3 + 3 = 12`, `12 + 7 = 19`). The proof transports the reduction from Corollary 4.7
and uses the quantitative estimates from
`theorem415_part2_randomness_endpoint`. The bounds are stated eventually because the
`Real.log (Real.log n)` correction is negative at `n = 2`; `theorem23` handles queried-position
compression and the eventual exponent conversion without adding a finite-prefix normalization. -/
theorem theorem415_part2 (ε : ℝ) (hε : 0 < ε) :
    ∃ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
      (instanceLength : ∀ n, Instance n → ℕ) (rand ell : ℕ → ℕ),
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (rand n : ℝ)
        ≤ (2 + C * Real.log (Real.log n) / PCP.BSVW03.sqrtLog n) * PCP.logInputSize n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (ell n : ℝ)
        ≤ (n : ℝ) ^ (2 + C * Real.log (Real.log n) / PCP.BSVW03.sqrtLog n)) ∧
      Nonempty (PCPSys 1 (1 / 2 + ε) rand (fun _ => 19) Instance Valid Invalid) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ) Instance Valid Invalid
        instanceLength ell) := by
  classical
  obtain ⟨γ, C₄, hγ, hC₄, h₄⟩ := lemma414 ε hε 12
  obtain ⟨μ₂, ε₂, hμ₂, hμε₂, _, h₃⟩ := lemma413 γ hγ 9
  obtain ⟨μ₃, ε₃, hμ₃, hμε₃, _, h₂⟩ := lemma413 μ₂ hμ₂ 6
  obtain ⟨μ₄, ε₄, hμ₄, hμε₄, _, h₁⟩ := lemma413 μ₃ hμ₃ 3
  obtain ⟨Instance, Valid, Invalid, instanceLength, r₀, a₀, ell, hr₀, ha₀, hEll₀,
      ⟨M, hansPos, hCircuit⟩, hRed⟩ :=
    corollary47 μ₄ hμ₄
  have hCS := mipMembershipCube_of_frontierDecision M hμε₄
    (fun n => ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (hansPos n))⟩) 16
    (fun n => threeProverDecisionSize_le (a₀ n)) hCircuit
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, r₁, a₁, hr₁, ha₁, hM₁, size₁, hCS₁⟩ :=
    h₁ r₀ a₀ (fun n => 1000 * (a₀ n) ^ 6) Instance Valid Invalid ⟨M⟩ hCS
  obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, r₂, a₂, hr₂, ha₂, hM₂, size₂, hCS₂⟩ :=
    h₂ r₁ a₁ size₁ Instance Valid Invalid hM₁ (hCS₁ ε₃ hμε₃.le)
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, r₃, a₃, hr₃, ha₃, hM₃, _, _⟩ :=
    h₃ r₂ a₂ size₂ Instance Valid Invalid hM₂ (hCS₂ ε₂ hμε₂.le)
  have hM₃' : Nonempty (MIP 12 1 γ r₃ a₃ Instance Valid Invalid) := by
    simpa using hM₃
  obtain ⟨r₄, hr₄, hP₄⟩ := h₄ r₃ a₃ Instance Valid Invalid hM₃'
  obtain ⟨C₀, hC₀, hr₀'⟩ := hr₀
  obtain ⟨A, hA, ha₀'⟩ := ha₀
  obtain ⟨Cell, hCell, hEll⟩ := hEll₀
  obtain ⟨Crand, hCrand, hrandBound⟩ :=
    theorem415_part2_randomness_endpoint
      r₀ a₀ r₁ a₁ r₂ a₂ r₃ a₃ r₄
      c₁ c₂ c₃ d₁ d₂ d₃ e₁ e₂ e₃ C₄ A C₀
      hc₁ hc₂ hc₃ hd₁ hd₂ hd₃ he₁ he₂ he₃ hC₄ hA hC₀
      hr₀' ha₀' hr₁ ha₁ hr₂ ha₂ hr₃ ha₃ hr₄
  refine ⟨Instance, Valid, Invalid, instanceLength, r₄, ell,
    ⟨Crand, hCrand, hrandBound⟩, ⟨Cell, hCell, hEll⟩, ?_, hRed⟩
  simpa using hP₄

/-! ## The printed exponent of Theorem 4.15, Part 2 is superpolynomial

See "Defects in the source" in the module docstring. Theorem 4.15, Part 2 prints "under
`n^{1+O(√log n log log n)}`-length preserving reductions". The declarations below make the defect
a checked claim rather than an editorial remark: `printedExponent_atTop` shows
`√log n · log log n → ∞`, `printedBound_superpolynomial` turns that into "the printed bound
eventually exceeds `n^C` for every fixed `C`", and `intendedExponent_tendsto_one` checks that the
denominator-corrected expression `1 + O((log log n)/√log n)` (Corollary 4.7), the same shape as
the *correctly* printed randomness bound of Part 2 itself, tends to `1`, i.e. is `n^{1+o(1)}` as
Theorem 2.3 requires. E47 is independent: the field-tower construction adds one to this leading
exponent, so the corrected bound tends to `2`. See `ERRATA.md`, E34. -/

/-- `√log n · log log n → ∞` as `n → ∞`.

This is the exponent-increment printed in Theorem 4.15, Part 2; that it diverges is exactly what
makes the printed length bound superpolynomial (`printedBound_superpolynomial`). -/
theorem printedExponent_atTop :
    Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log n) * Real.log (Real.log n))
      Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Filter.Tendsto.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hlog)
    (Real.tendsto_log_atTop.comp hlog)

/-- **The length bound printed in Theorem 4.15, Part 2 is superpolynomial.**

For every fixed exponent `C`, the printed bound `n^{1 + √log n · log log n}` eventually exceeds
`n^C`. So "`n^{1+O(√log n log log n)}`-length preserving" is not a polynomial length restriction
at all, and in particular cannot be the bound of Corollary 4.7, which Part 2's own proof starts
from, nor can it imply Theorem 2.3's `n^{1+o(1)}` (which the paper says Part 2 implies). -/
theorem printedBound_superpolynomial (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ C < (n : ℝ) ^ (1 + Real.sqrt (Real.log n) * Real.log (Real.log n)) := by
  have hexp : ∀ᶠ n : ℕ in Filter.atTop,
      C - 1 < Real.sqrt (Real.log n) * Real.log (Real.log n) :=
    printedExponent_atTop.eventually_gt_atTop (C - 1)
  have hone : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) < (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 1] with n hn
    exact_mod_cast hn
  filter_upwards [hexp, hone] with n hn hn1
  rw [Real.rpow_lt_rpow_left_iff hn1]
  linarith

/-- `(log log n)/√log n → 0`: the sub-logarithmic correction delivered by Corollary 4.7
and printed — correctly — in the *randomness* bound of Theorem 4.15, Part 2. -/
theorem tendsto_logLog_div_sqrtLog_nhds_zero :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.sqrt (Real.log n))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    simpa [Real.sqrt_eq_rpow] using h
  exact h0.comp hlog

/-- The denominator-corrected paper expression `1 + (log log n)/√log n` tends to `1`, as the
printed Theorem 2.3 headline requires.

Contrast `printedExponent_atTop`: the printed exponent of Theorem 4.15, Part 2 diverges instead.
The two differ only by which side of the fraction `√log n` sits on. This analytic fact does not
remove E47's separate field-tower leading coefficient; the corrected construction tends to `2`. -/
theorem intendedExponent_tendsto_one :
    Filter.Tendsto (fun n : ℕ => 1 + Real.log (Real.log n) / Real.sqrt (Real.log n))
      Filter.atTop (nhds 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop (α := ℕ))).add
    tendsto_logLog_div_sqrtLog_nhds_zero

/-! ## Corrected consequence of "Part 2 implies Theorem 2.3" -/


/-! ### Theorem 2.3's exponent comparison

The three lemmas below follow the paper's order after Theorem 4.15 Part 2: first absorb the
`sqrt(log n) * log(log n)` correction, then convert the randomness bound through the `2^(rand+19)`
proof-image estimate, and finally convert the length `rpow`.  They are stated eventually, as in
the paper, and keep the correction, base-change factor, and additive nineteen visible until the
final inequality. -/

/-- Eventually `C·√log n·log log n + 19·log 2 ≤ (log n)^c`, for every `c > 1/2` and `C > 0`. -/
theorem theorem23_correction_endpoint (c C : ℝ) (hc : 1 / 2 < c) (hC : 0 < C) :
    ∀ᶠ n : ℕ in Filter.atTop,
      C * PCP.BSVW03.sqrtLog n * Real.log (Real.log (n : ℝ)) +
          19 * Real.log 2 ≤ (Real.log (n : ℝ)) ^ c := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hxpos : ∀ᶠ n : ℕ in Filter.atTop, 0 < Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    exact Real.log_pos (by exact_mod_cast hn)
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  have hlogTwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogTwoLe : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hlogTwoGeHalf : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hbase : ∀ᶠ x : ℝ in Filter.atTop,
      Real.sqrt x * Real.log x ≤ (1 / (4 * C)) * x ^ c := by
    have hlittle := isLittleO_log_rpow_atTop (r := c - 1 / 2) (by linarith)
    have hbound := hlittle.bound (by positivity : (0 : ℝ) < 1 / (4 * C))
    filter_upwards [hbound, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hlognonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hpow_nonneg : 0 ≤ x ^ (c - 1 / 2) := Real.rpow_nonneg hx0.le _
    have hx' : |Real.log x| ≤ (1 / (4 * C)) * |x ^ (c - 1 / 2)| := by
      simpa [Real.norm_eq_abs] using hx
    have hlog : Real.log x ≤ (1 / (4 * C)) * x ^ (c - 1 / 2) := by
      rw [abs_of_nonneg hlognonneg, abs_of_nonneg hpow_nonneg] at hx'
      exact hx'
    rw [Real.sqrt_eq_rpow]
    calc
      x ^ ((1 : ℝ) / 2) * Real.log x ≤
          x ^ ((1 : ℝ) / 2) * ((1 / (4 * C)) * x ^ (c - 1 / 2)) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
      _ = (1 / (4 * C)) * (x ^ ((1 : ℝ) / 2) * x ^ (c - 1 / 2)) := by ring
      _ = (1 / (4 * C)) * x ^ c := by
        rw [← Real.rpow_add hx0]
        ring_nf
  have hbaseN := hlog.eventually hbase
  have hsle : ∀ᶠ n : ℕ in Filter.atTop,
      PCP.BSVW03.sqrtLog n ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    filter_upwards [hnTwo] with n hn
    have hL : PCP.logInputSize n = Real.log (n : ℝ) / Real.log 2 := by
      simp [PCP.logInputSize, Nat.max_eq_left hn]
    have hLnonneg : 0 ≤ PCP.logInputSize n := by
      rw [hL]
      positivity
    have hLle : PCP.logInputSize n ≤ 2 * Real.log (n : ℝ) := by
      rw [hL]
      apply (div_le_iff₀ hlogTwo).2
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by
        exact_mod_cast (by omega : 1 ≤ n))]
    have hsquare : (PCP.BSVW03.sqrtLog n) ^ 2 = PCP.logInputSize n := by
      dsimp [PCP.BSVW03.sqrtLog]
      exact Real.sq_sqrt hLnonneg
    have hsnonneg : 0 ≤ PCP.BSVW03.sqrtLog n := PCP.BSVW03.sqrtLog_nonneg n
    have hxnonneg : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have hsqrt : (Real.sqrt (Real.log (n : ℝ))) ^ 2 = Real.log (n : ℝ) := by
      exact Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    nlinarith [hLle]
  have hloglog : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hlog
  have hloglogNonneg : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (Real.log (n : ℝ)) :=
    hloglog.eventually_ge_atTop 1
  have hcorrection : ∀ᶠ n : ℕ in Filter.atTop,
      C * PCP.BSVW03.sqrtLog n * Real.log (Real.log (n : ℝ)) ≤
        (1 / 2) * (Real.log (n : ℝ)) ^ c := by
    filter_upwards [hsle, hbaseN, hxpos, hloglogNonneg] with n hs hb hx hll
    have hu : 0 ≤ Real.log (Real.log (n : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hs hu
    have hmul' : C * PCP.BSVW03.sqrtLog n * Real.log (Real.log (n : ℝ)) ≤
        C * (2 * Real.sqrt (Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ)) := by
      nlinarith
    have hscaled := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C * 2)
    calc
      C * PCP.BSVW03.sqrtLog n * Real.log (Real.log (n : ℝ)) ≤
          C * (2 * Real.sqrt (Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ)) := hmul'
      _ = C * 2 * (Real.sqrt (Real.log (n : ℝ)) *
          Real.log (Real.log (n : ℝ))) := by ring
      _ ≤ C * 2 * ((1 / (4 * C)) * (Real.log (n : ℝ)) ^ c) := hscaled
      _ = (1 / 2) * (Real.log (n : ℝ)) ^ c := by field_simp; ring
  have hconstant : ∀ᶠ n : ℕ in Filter.atTop,
      19 * Real.log 2 ≤ (1 / 2) * (Real.log (n : ℝ)) ^ c := by
    have hpow : Filter.Tendsto (fun x : ℝ => x ^ c) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by linarith)
    have hpowN : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ c)
        Filter.atTop Filter.atTop := hpow.comp hlog
    have hpowN' := hpowN.eventually_ge_atTop (38 * Real.log 2)
    filter_upwards [hpowN'] with n hn
    nlinarith
  filter_upwards [hcorrection, hconstant] with n h₁ h₂
  nlinarith

/-- If eventually `rand n ≤ (2 + C·(log log n)/√log n)·log₂ n`, then eventually
`2^(rand n + 19) ≤ exp((log n)^c)·n²`, for every `c > 1/2`. This bounds the compressed proof
length. -/
theorem theorem23_proofSize_endpoint (c C : ℝ) (hc : 1 / 2 < c) (hC : 0 < C)
    (rand : ℕ → ℕ)
    (hrand : ∀ᶠ n : ℕ in Filter.atTop,
      (rand n : ℝ) ≤
        (2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) *
          PCP.logInputSize n) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((2 ^ (rand n + 19) : ℕ) : ℝ) ≤
        Real.exp ((Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2 := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hlog
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  have hgeom : ∀ᶠ n : ℕ in Filter.atTop,
      0 < Real.log (n : ℝ) ∧ 0 < PCP.BSVW03.sqrtLog n ∧
        (PCP.BSVW03.sqrtLog n) ^ 2 = PCP.logInputSize n ∧
        Real.log (n : ℝ) = Real.log 2 * PCP.logInputSize n ∧
        0 ≤ Real.log (Real.log (n : ℝ)) := by
    filter_upwards [hnTwo, hloglog.eventually_ge_atTop 0] with n hn hll
    have hx : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hL : PCP.logInputSize n = Real.log (n : ℝ) / Real.log 2 := by
      simp [PCP.logInputSize, Nat.max_eq_left hn]
    have hLpos : 0 < PCP.logInputSize n := by rw [hL]; positivity
    have hsquare : (PCP.BSVW03.sqrtLog n) ^ 2 = PCP.logInputSize n := by
      dsimp [PCP.BSVW03.sqrtLog]
      exact Real.sq_sqrt hLpos.le
    have hspos : 0 < PCP.BSVW03.sqrtLog n := by
      dsimp [PCP.BSVW03.sqrtLog]
      exact Real.sqrt_pos.2 hLpos
    refine ⟨hx, hspos, hsquare, ?_, ?_⟩
    · rw [hL]
      field_simp
    · linarith
  have hcorr := theorem23_correction_endpoint c C hc hC
  filter_upwards [hrand, hgeom, hcorr, hnTwo] with n hr
    ⟨hx, hs, hsquare, hxL, hu⟩ hcorr hn
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hsne : PCP.BSVW03.sqrtLog n ≠ 0 := ne_of_gt hs
  have hr' : (rand n : ℝ) + 19 ≤
      (2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) *
          PCP.logInputSize n + 19 := by linarith
  have hlogpow : Real.log 2 * ((rand n : ℝ) + 19) ≤
      2 * Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ c := by
    have hmul := mul_le_mul_of_nonneg_left hr' hlog2.le
    have hratio : PCP.logInputSize n /
          PCP.BSVW03.sqrtLog n = PCP.BSVW03.sqrtLog n := by
      apply (div_eq_iff hsne).2
      simpa [pow_two] using hsquare.symm
    have hrewrite : Real.log 2 *
          ((2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) *
            PCP.logInputSize n + 19) =
        2 * Real.log (n : ℝ) + C * Real.log 2 * PCP.BSVW03.sqrtLog n *
            Real.log (Real.log (n : ℝ)) + 19 * Real.log 2 := by
      calc
        Real.log 2 *
              ((2 + C * Real.log (Real.log (n : ℝ)) /
                PCP.BSVW03.sqrtLog n) * PCP.logInputSize n + 19) =
            2 * (Real.log 2 * PCP.logInputSize n) +
              C * Real.log 2 * (PCP.logInputSize n /
                PCP.BSVW03.sqrtLog n) * Real.log (Real.log (n : ℝ)) +
              19 * Real.log 2 := by field_simp
        _ = 2 * Real.log (n : ℝ) + C * Real.log 2 * PCP.BSVW03.sqrtLog n *
              Real.log (Real.log (n : ℝ)) + 19 * Real.log 2 := by
          rw [hxL.symm, hratio]
    calc
      Real.log 2 * ((rand n : ℝ) + 19) ≤
          Real.log 2 * ((2 + C * Real.log (Real.log (n : ℝ)) /
            PCP.BSVW03.sqrtLog n) * PCP.logInputSize n + 19) := hmul
      _ = 2 * Real.log (n : ℝ) + C * Real.log 2 * PCP.BSVW03.sqrtLog n *
          Real.log (Real.log (n : ℝ)) + 19 * Real.log 2 := hrewrite
      _ ≤ 2 * Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ c := by
        have hcoeff := mul_le_mul_of_nonneg_right hlog2le
          (by positivity : 0 ≤ C * PCP.BSVW03.sqrtLog n *
            Real.log (Real.log (n : ℝ)))
        have hcoeff' : C * Real.log 2 * PCP.BSVW03.sqrtLog n *
              Real.log (Real.log (n : ℝ)) ≤
            C * PCP.BSVW03.sqrtLog n * Real.log (Real.log (n : ℝ)) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hcoeff
        linarith [hcorr, hcoeff']
  have hlogpow' : Real.log 2 * ((rand n + 19 : ℕ) : ℝ) ≤
      (Real.log (n : ℝ)) ^ c + 2 * Real.log (n : ℝ) := by
    simpa [Nat.cast_add, add_comm, add_left_comm] using hlogpow
  have hpow_eq : ((2 ^ (rand n + 19) : ℕ) : ℝ) =
      Real.exp (Real.log 2 * ((rand n + 19 : ℕ) : ℝ)) := by
    rw [Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ (rand n + 19) =
        (2 : ℝ) ^ ((rand n + 19 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    rw [Real.rpow_def_of_pos (by norm_num)]
  calc
    ((2 ^ (rand n + 19) : ℕ) : ℝ) =
        Real.exp (Real.log 2 * ((rand n + 19 : ℕ) : ℝ)) := hpow_eq
    _ ≤ Real.exp ((Real.log (n : ℝ)) ^ c + 2 * Real.log (n : ℝ)) :=
      Real.exp_le_exp.mpr hlogpow'
    _ = Real.exp ((Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2 := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [Real.exp_add, show 2 * Real.log (n : ℝ) =
        Real.log (n : ℝ) + Real.log (n : ℝ) by ring, Real.exp_add,
        Real.exp_log hnpos]
      ring

/-- If eventually `ell n ≤ n^(2 + C·(log log n)/√log n)`, then eventually
`ell n ≤ exp((log n)^c)·n²`, for every `c > 1/2`. This is the length conversion for Theorem 2.3. -/
theorem theorem23_length_endpoint (c C : ℝ) (hc : 1 / 2 < c) (hC : 0 < C)
    (ell : ℕ → ℕ)
    (hell : ∀ᶠ n : ℕ in Filter.atTop,
      (ell n : ℝ) ≤ (n : ℝ) ^
        (2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (ell n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2 := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hlog
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  have hgeom : ∀ᶠ n : ℕ in Filter.atTop,
      0 < Real.log (n : ℝ) ∧ 0 < PCP.BSVW03.sqrtLog n ∧
        (PCP.BSVW03.sqrtLog n) ^ 2 = PCP.logInputSize n ∧
        Real.log (n : ℝ) = Real.log 2 * PCP.logInputSize n ∧
        0 ≤ Real.log (Real.log (n : ℝ)) := by
    filter_upwards [hnTwo, hloglog.eventually_ge_atTop 0] with n hn hll
    have hx : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hL : PCP.logInputSize n = Real.log (n : ℝ) / Real.log 2 := by
      simp [PCP.logInputSize, Nat.max_eq_left hn]
    have hLpos : 0 < PCP.logInputSize n := by rw [hL]; positivity
    have hsquare : (PCP.BSVW03.sqrtLog n) ^ 2 = PCP.logInputSize n := by
      dsimp [PCP.BSVW03.sqrtLog]
      exact Real.sq_sqrt hLpos.le
    have hspos : 0 < PCP.BSVW03.sqrtLog n := by
      dsimp [PCP.BSVW03.sqrtLog]
      exact Real.sqrt_pos.2 hLpos
    refine ⟨hx, hspos, hsquare, ?_, ?_⟩
    · rw [hL]
      field_simp
    · linarith
  have hcorr := theorem23_correction_endpoint c C hc hC
  filter_upwards [hell, hgeom, hcorr, hnTwo] with n helln
    ⟨hx, hs, hsquare, hxL, hu⟩ hcorr hn
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hsne : PCP.BSVW03.sqrtLog n ≠ 0 := ne_of_gt hs
  have hratio : PCP.logInputSize n /
        PCP.BSVW03.sqrtLog n = PCP.BSVW03.sqrtLog n := by
    apply (div_eq_iff hsne).2
    simpa [pow_two] using hsquare.symm
  have hratioX : Real.log (n : ℝ) / PCP.BSVW03.sqrtLog n =
        Real.log 2 * (PCP.logInputSize n / PCP.BSVW03.sqrtLog n) := by
    rw [hxL]
    ring
  have hexp : Real.log (n : ℝ) *
        (2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) ≤
      (Real.log (n : ℝ)) ^ c + 2 * Real.log (n : ℝ) := by
    have hrewrite : Real.log (n : ℝ) *
          (2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) =
        2 * Real.log (n : ℝ) + C * Real.log 2 * PCP.BSVW03.sqrtLog n *
          Real.log (Real.log (n : ℝ)) := by
      calc
        Real.log (n : ℝ) *
              (2 + C * Real.log (Real.log (n : ℝ)) /
                PCP.BSVW03.sqrtLog n) =
            2 * Real.log (n : ℝ) + C * (Real.log (n : ℝ) /
              PCP.BSVW03.sqrtLog n) * Real.log (Real.log (n : ℝ)) := by field_simp
        _ = 2 * Real.log (n : ℝ) + C * Real.log 2 *
              (PCP.logInputSize n /
                PCP.BSVW03.sqrtLog n) * Real.log (Real.log (n : ℝ)) := by
          rw [hratioX]
          ring
        _ = 2 * Real.log (n : ℝ) + C * Real.log 2 * PCP.BSVW03.sqrtLog n *
              Real.log (Real.log (n : ℝ)) := by rw [hratio]
    rw [hrewrite]
    have hcoeff := mul_le_mul_of_nonneg_right hlog2le
      (by positivity : 0 ≤ C * PCP.BSVW03.sqrtLog n *
        Real.log (Real.log (n : ℝ)))
    have hcoeff' : C * Real.log 2 * PCP.BSVW03.sqrtLog n *
          Real.log (Real.log (n : ℝ)) ≤
        C * PCP.BSVW03.sqrtLog n * Real.log (Real.log (n : ℝ)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcoeff
    linarith [hcorr, hcoeff']
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    (ell n : ℝ) ≤ (n : ℝ) ^
        (2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) := helln
    _ = Real.exp (Real.log (n : ℝ) *
        (2 + C * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n)) := by
      rw [Real.rpow_def_of_pos hnpos]
    _ ≤ Real.exp ((Real.log (n : ℝ)) ^ c + 2 * Real.log (n : ℝ)) :=
      Real.exp_le_exp.mpr hexp
    _ = Real.exp ((Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2 := by
      rw [Real.exp_add, show 2 * Real.log (n : ℝ) =
        Real.log (n : ℝ) + Real.log (n : ℝ) by ring, Real.exp_add,
        Real.exp_log hnpos]
      ring

/-- **Corrected Theorem 2.3, from Theorem 4.15**:

> For every `c > 0.5`, the construction has a **19-query** PCP system with oracle length
> and reduction length at most `exp((log n)^c)·n²` eventually.

This is derived from the corrected `theorem415_part2`, with the proof length bounded by
queried-position compression (`exists_pcpsys_proofSize_le`). The same lower-order comparison used
by the paper absorbs `O((log log k)/√log k)` into `exp((log k)^c)` for every `c > 1/2`; E47's
leading quadratic factor remains.

**Not captured**: running time — this library has no computability model, so the
`RandomizedReduction` records only the length-preservation, per the convention documented in the
module `PCP.GoldreichSudan.StageThree.Basic`. Oracle length is `PCPSys.proofSize`. The asymptotic
notation of the paper is formalized as an eventual bound; no finite-prefix normalization is
added. -/
theorem theorem23_stageThree_paper (c : ℝ) (hc : 1 / 2 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
      (instanceLength : ∀ n, Instance n → ℕ) (rand ell : ℕ → ℕ)
      (V : PCPSys 1 (1 / 2 + ε) rand (fun _ => 19) Instance Valid Invalid),
      (∀ᶠ n : ℕ in Filter.atTop,
        (V.proofSize n : ℝ) ≤ Real.exp ((Real.log n) ^ c) * (n : ℝ) ^ 2) ∧
      (∀ᶠ k : ℕ in Filter.atTop,
        (ell k : ℝ) ≤ Real.exp ((Real.log k) ^ c) * (k : ℝ) ^ 2) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ) Instance Valid Invalid
        instanceLength ell) := by
  obtain ⟨Instance, Valid, Invalid, instanceLength, rand, ell, hrand, hell, hV, hRed⟩ :=
    theorem415_part2 ε hε
  obtain ⟨Crand, hCrand, hrandBound⟩ := hrand
  obtain ⟨Cell, hCell, hEllBound⟩ := hell
  obtain ⟨V⟩ := hV
  obtain ⟨V', hProofSize⟩ := exists_pcpsys_proofSize_le V
  have hProofBound := theorem23_proofSize_endpoint c Crand hc hCrand rand hrandBound
  have hLengthBound := theorem23_length_endpoint c Cell hc hCell ell hEllBound
  refine ⟨Instance, Valid, Invalid, instanceLength, rand, ell, V', ?_, hLengthBound, hRed⟩
  filter_upwards [hProofBound] with n hbound
  have hcast : (V'.proofSize n : ℝ) ≤ ((2 ^ (rand n + 19) : ℕ) : ℝ) := by
    exact_mod_cast hProofSize n
  exact hcast.trans hbound

/-- **Corrected Theorem 2.3.** For every fixed randomness slack
`δ > 0` and soundness slack `ε > 0`, sized 3SAT has a 19-query PCP with eventual randomness at
most `(6+δ) log₂ n`. Its proof carrier is compressed to the complete queried-position image, so
it has at most `2^(rand n + 19)` positions. The accompanying reduction is the identity reduction
and therefore has exact length `n`.

This theorem uses the circuit-size-aware `PCP.HarshaSudan.theorem2`, padding its 16-query
verifier to 19 queries. -/
theorem theorem23 (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (rand : ℕ → ℕ)
      (V : PCPSys 1 (1 / 2 + ε) rand (fun _ => 19)
        PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
        (fun _ φ => ¬ PCP.sizedThreeSATSatisfiable φ)),
      (∀ᶠ n : ℕ in Filter.atTop,
        (rand n : ℝ) ≤ (6 + δ) * PCP.logInputSize n) ∧
      (∀ n, V.proofSize n ≤ 2 ^ (rand n + 19)) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
        PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
        (fun _ φ => ¬ PCP.sizedThreeSATSatisfiable φ)
        (fun n _ => n) (fun n => n)) := by
  obtain ⟨rand, N, hrand, ⟨P₁₆⟩⟩ := PCP.HarshaSudan.theorem2 δ ε hδ hε
  let P₁₉ : PCP.HarshaSudan.PCPMembership PCP.SizedThreeSAT
      (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
      1 (1 / 2 + ε) rand (fun _ => 19) :=
    P₁₆.mono le_rfl le_rfl (fun _ => le_rfl) (fun _ => by norm_num)
  obtain ⟨P, hproof⟩ := PCP.HarshaSudan.exists_pcpMembership_proofSize_le P₁₉
  let V := pcpsysOfSmallLanguage P
  refine ⟨rand, V, ?_, hproof, ⟨sizedThreeSATIdentityReduction⟩⟩
  exact Filter.eventually_atTop.2 ⟨N, fun n hn => hrand n hn⟩

end

end
end PCP.GoldreichSudan
