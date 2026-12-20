import PCP.HarshaSudan.AroraSudan.Composition
import PCP.HarshaSudan.TapeSampler

/-!
# The Arora–Safra circuit verifier `V₂`, as a `CircuitVerifier`

The composed verifier of Arora–Sudan (*Improved low degree testing and its applications*), §B.2,
in module `PCP.HarshaSudan.AroraSudan.Composition`, uses Arora–Safra's Theorem 3.5 verifier
through the interface `CircuitVerifier` + `CircuitVerifier.Spec` (the properties §B.2 lists for
`V₂`).  This file builds a `CircuitVerifier` from the §4.2.1 material of
`PCP.HarshaSudan.AroraSafra.Verifier` and proves both clauses of `Spec`.

## The verifier

Arora–Sudan's note after the soundness property of `V₂` (§B.2) allows replacing Arora–Safra's own
zero-tester/sum-check analysis (error a constant `1/8`) by a Schwartz–Zippel argument, because
Lemma 31 only needs soundness against an oracle of degree `≤ d`.  So the verifier built here is
the vanishing-ideal one:

* Arora–Safra's §4.2.1 vanishing condition says the assignment encoded by the oracle satisfies the
  formula iff `g_A` vanishes on the cube `H^N`;
* `PCP.ABSSW.exists_zeroGridVanishingCertificate` (Corollary 2.10 of
  Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple algebraic proof of the PCP theorem*)
  turns that into the two global identities `M(a,0) = 0` and `M(a, Z_H(a)) = g_A(a)`, valid for
  all `a ∈ F^N`;
* the verifier picks one random `a ∈ F^N` and checks those two identities at `a`.

Evaluating them at `a` costs exactly five oracle values: `g_A(a)` needs the assignment at the
three points `w₁(a), w₂(a), w₃(a)` (Arora–Safra: "requires the value of `A` at three random
points"), and the two certificate reads are one point each.  Hence `a₂ = 5`.

All five are answers of the single oracle `f_{p+1}`, as the interface demands: the three
assignment reads and the two certificate reads go through affine maps `wcoord`/`mcoord` into
`F^m`, which is Arora–Sudan's "we pad the number of variables to the maximum amount".

## The randomness of `V₂`

`V₂` needs a uniform point `a ∈ F^N`, but its randomness is a bit tape `RandTape r₂`, of
cardinality `2^{r₂}`.  `exists_circuitVerifier_spec` decodes the tape by a bijection and
therefore assumes `2^{r₂} = |F|^N`, which forces `|F|` to be a power of two (for `N ≥ 1`).

That cannot be met together with what the composition demands of the same field.  Step 4 of the
composed verifier interpolates a curve through the forced nodes `1, …, a₂+p ∈ F`, and needs them
distinct: `forcedCoord_injective_of_charP` requires `char F > a₂+p`, so `|F|` is a power of an odd
prime and not a power of two once `a₂+p ≥ 2`.

The resolution is the one §B.2 already applies to its own sample space (whose factor
`|NonForcedParam F (a₂+p)| = |F| − (a₂+p)` need not be a power of two either): sample the tape
approximately.  `PCP.HarshaSudan.AroraSudan.exists_tapeSampler` (module
`PCP.HarshaSudan.TapeSampler`) produces, for any `t`, a decoding `samp : RandTape r₂ → F^N`
with `r₂ ≤ ⌈log₂ |F|^N⌉ + t` under which every event's tape-probability exceeds its uniform
probability by at most `2^{-t}`.  That one-sided slack is exactly what soundness needs, so the cost
is a `+ 2^{-t}` absorbed into `e₂`.  Completeness is unaffected: it holds at every random string,
hence under any decoding.  This is `exists_circuitVerifier_spec_tape`, which has no arithmetic
hypothesis on `|F|` and so applies over the prime fields the composition requires.
`exists_circuitVerifier_spec` covers the power-of-two case.

## Main results

* `circuitVerifier_spec` — both clauses of `CircuitVerifier.Spec`, hence
  `exists_circuitVerifier_spec : ∃ V₂, V₂.Spec d e₂` with
  `e₂ = 6·max h d·k / |F|`, which is the `poly(m,d,log|𝒞|)/|F|` of `V₂`'s soundness property —
  under the hypothesis `2^{r₂} = |F|^N`.
* `tapeCircuitVerifier_spec` / `exists_circuitVerifier_spec_tape` — the same two clauses with the
  tape sampler in place of the bijection, at `e₂ = 6·max h d·k / |F| + 2^{-t}` and with no
  hypothesis on `|F|`.
* `ArithCircuit.satisfies_of_validProof` — the meaning of the accepted predicate: an oracle
  satisfying the verifier's `Satisfies` encodes a satisfying assignment, so the soundness clause
  is a statement about satisfiability.
* `ArithCircuit.exists_certificate` — the converse at the level of the certificate: a
  satisfying assignment admits a degree-`6·max h d` certificate.
* `ArithCircuit.exists_validProof_of_satisfying` — the padding step combining that certificate
  and the assignment into a single oracle, given a `Split` of the readers.

## The variable index type

`ArithCircuit` carries its own finite variable type `Var` together with a placement
`varLoc : Var → (Fin m → F)`, and `wcoord_eval` says the reader recovers `varLoc (v j)` for
`v : Fin 3 → Var`.  Indexing variables by the whole ambient oracle space `Fin m → F` instead would
make `wcoord_eval` a statement about all of `(F^m)^3`, hence `points c` injective there, hence
`|F|^{3m} ≤ |H|^N`; together with `Split`'s `N + N ≤ m` this forces `m = N = 0`
(`ArithCircuit.eq_zero_of_split_of_ambient` in module `PCP.HarshaSudan.AroraSafra.Arithmetization`).
With variable indexing, `Split`'s `N + N ≤ m` is harmless:
`PCP.HarshaSudan.AroraSafra.cubeCircuit` (in the same module) is a non-degenerate instance,
`Var = Clause = H^{m_v}`, `N = 4 m_v`, `m = 2N + 1`, with `cubeCircuit.split` a `Split` and
`H.card ^ m_v` clauses.
-/

namespace PCP.HarshaSudan
section
namespace AroraSafra

open scoped BigOperators

open PCP.HarshaSudan.AroraSudan (CircuitVerifier)

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## The statement: an arithmetized circuit -/

/-- **The input `𝒞` of `V₂`, arithmetized.**

This is the data Arora–Safra's §4.2.1 attaches to a 3CNF formula: the clause structure (`var`,
`pol`), the cube `H = [0,h]`, the degree-`h` extensions `χ̂ⱼ`, `ŝⱼ`, the affine readers of the
global oracle, and the identification of the cube `H^N` with (clause, variable triple) pairs.  All
of it is *data about the input*, computed from the circuit before the oracle is ever consulted;
none of it mentions the oracle.

`m` is the number of variables of the global oracle `f_{p+1}`, `N` that of `g_A` (`4m` in the
paper), `h` the degree of the extensions, and `k` an upper bound for `|H|`.

**The variable index type is its own field.**  `Var` is a finite type with a *placement*
`varLoc : Var → (Fin m → F)` recording where in `F^m` the oracle stores each variable, as
`algebraicClausePoly_eq_zero_iff` is stated.  Using the whole ambient oracle space `Fin m → F` as
the variable index type, with `wcoord_eval` quantified over *all* `v : Fin 3 → (Fin m → F)`,
would force `points c` to be injective on the whole of `(F^m)^3`, hence `|F|^{3m} ≤ |H|^N`, i.e.
`N ≳ 3m`, which is incompatible with `Split`'s `N + N ≤ m`
(`PCP.HarshaSudan.AroraSafra.ArithCircuit.eq_zero_of_split_of_ambient`).  With variable indexing
the Arora–Safra parameters `Var = Clause = H^{m_v}`, `N = 4 m_v`, `m = 2N + 1` are consistent, and
`PCP.HarshaSudan.AroraSafra.cubeCircuit` exhibits them. -/
structure ArithCircuit (F : Type) [Field F] [Fintype F] [DecidableEq F] (m N h k : ℕ) :
    Type 1 where
  /-- The clause index type. -/
  Clause : Type
  /-- The clauses form a finite set. -/
  clauseFintype : Fintype Clause
  /-- The variable index type: Arora–Safra's `{1, …, n}`, not the oracle's ambient space. -/
  Var : Type
  /-- The variables form a finite set. -/
  varFintype : Fintype Var
  /-- Variables have decidable equality (they are addresses). -/
  varDecEq : DecidableEq Var
  /-- Where in `F^m` the global oracle stores the variable `w`. -/
  varLoc : Var → (Fin m → F)
  /-- The `j`-th variable of clause `c`. -/
  var : Fin 3 → Clause → Var
  /-- `sⱼ(c)`: `1` for an unnegated occurrence, `0` for a negated one. -/
  pol : Fin 3 → Clause → F
  /-- The cube `[0,h] ⊆ F`. -/
  H : Finset F
  /-- The cube is nonempty. -/
  H_nonempty : H.Nonempty
  /-- `|H| ≤ k`; the soundness error is stated in terms of `k`. -/
  H_card_le : H.card ≤ k
  /-- `χ̂ⱼ`, the extension of the variable-match indicator `χⱼ`. -/
  chiHat : Fin 3 → MvPolynomial (Fin N) F
  /-- `ŝⱼ`, the extension of the polarity `sⱼ`. -/
  sHat : Fin 3 → MvPolynomial (Fin N) F
  /-- `deg χ̂ⱼ ≤ h`. -/
  chiHat_degree : ∀ j, (chiHat j).totalDegree ≤ h
  /-- `deg ŝⱼ ≤ h`. -/
  sHat_degree : ∀ j, (sHat j).totalDegree ≤ h
  /-- The affine reader `wⱼ : F^N → F^m` picking the `j`-th variable block. -/
  wcoord : Fin 3 → Fin m → MvPolynomial (Fin N) F
  /-- `wⱼ` is affine. -/
  wcoord_degree : ∀ j i, (wcoord j i).totalDegree ≤ 1
  /-- The affine reader `F^{N+N} → F^m` picking the certificate block. -/
  mcoord : Fin m → MvPolynomial (Fin (N + N)) F
  /-- The certificate reader is affine. -/
  mcoord_degree : ∀ i, (mcoord i).totalDegree ≤ 1
  /-- Arora–Safra's identification of the cube with (clause, triple) pairs. -/
  points : Clause → (Fin 3 → Var) → (Fin N → F)
  /-- Those points lie on the cube. -/
  points_mem : ∀ c v i, points c v i ∈ H
  /-- `χ̂ⱼ` extends `χⱼ`, on the diagonal.  Stated as two implications rather than as one `if`, so
  that the field mentions no `Decidable` instance. -/
  chiHat_eval_self : ∀ c v j, v j = var j c →
    MvPolynomial.eval (points c v) (chiHat j) = 1
  /-- `χ̂ⱼ` extends `χⱼ`, off the diagonal. -/
  chiHat_eval_ne : ∀ c v j, v j ≠ var j c →
    MvPolynomial.eval (points c v) (chiHat j) = 0
  /-- `ŝⱼ` extends `sⱼ`. -/
  sHat_eval : ∀ c v j, MvPolynomial.eval (points c v) (sHat j) = pol j c
  /-- `wⱼ` reads the *placement* of the `j`-th variable of the triple.  This quantifies over
  variable *indices* `v : Fin 3 → Var`, not over arbitrary points of `F^m` (see the structure
  docstring). -/
  wcoord_eval : ∀ c v j,
    (fun i => MvPolynomial.eval (points c v) (wcoord j i)) = varLoc (v j)

namespace ArithCircuit

variable {m N h k : ℕ}

instance (C : ArithCircuit F m N h k) : Fintype C.Clause := C.clauseFintype

instance (C : ArithCircuit F m N h k) : Fintype C.Var := C.varFintype

instance (C : ArithCircuit F m N h k) : DecidableEq C.Var := C.varDecEq

/-- `χ̂ⱼ` extends `χⱼ`, in the `if`-form `algebraicClausePoly_eq_zero_iff` uses. -/
theorem chiHat_eval (C : ArithCircuit F m N h k) (c : C.Clause) (v : Fin 3 → C.Var)
    (j : Fin 3) :
    MvPolynomial.eval (C.points c v) (C.chiHat j) =
      if v j = C.var j c then (1 : F) else 0 := by
  by_cases hv : v j = C.var j c
  · rw [C.chiHat_eval_self c v j hv]; simp [hv]
  · rw [C.chiHat_eval_ne c v j hv]; simp [hv]

/-- The field-valued assignment the oracle `P` encodes: the oracle read at each variable's
placement. -/
def assign (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) : C.Var → F :=
  fun w => MvPolynomial.eval (C.varLoc w) P

/-! ### The polynomials attached to an oracle -/

/-- `Â(wⱼ)`: the global oracle read through the `j`-th assignment reader. -/
def assignPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) (j : Fin 3) :
    MvPolynomial (Fin N) F :=
  MvPolynomial.bind₁ (C.wcoord j) P

/-- Arora–Safra's clause polynomial `g_A` for the assignment encoded by `P`. -/
def gPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin N) F :=
  algebraicClausePoly C.chiHat C.sHat (C.assignPoly P)

/-- The certificate `M` the oracle claims, read through `mcoord`. -/
def certPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin (N + N)) F :=
  MvPolynomial.bind₁ C.mcoord P

/-- Corollary 2.10's first identity as a polynomial: `M(X, 0)`. -/
def originPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin N) F :=
  PCP.ABSSW.zeroGridOriginSubstitute (C.certPoly P)

/-- Corollary 2.10's second identity as a polynomial: `M(X, Z_H(X)) − g_A(X)`. -/
def graphPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin N) F :=
  PCP.ABSSW.zeroGridGraphDifference C.H (C.certPoly P) (C.gPoly P)

/-- **`𝒞` is satisfied by `f_{p+1}`** (the "`f_{p+1}` satisfies `𝒞`" of `V₂`'s soundness property):
the oracle's certificate block really certifies that `g_A` vanishes on the cube, i.e. Corollary
2.10's two identities hold at *every* point.  `satisfies_of_validProof` below shows this does
imply the encoded assignment satisfies every clause. -/
def ValidProof (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) : Prop :=
  (∀ a : Fin N → F, MvPolynomial.eval a (C.originPoly P) = 0) ∧
  (∀ a : Fin N → F, MvPolynomial.eval a (C.graphPoly P) = 0)

/-! ### The five query points -/

/-- The `j`-th assignment query `wⱼ(a) ∈ F^m`. -/
def wPoint (C : ArithCircuit F m N h k) (a : Fin N → F) (j : Fin 3) : Fin m → F :=
  fun i => MvPolynomial.eval a (C.wcoord j i)

/-- The point of `F^{N+N}` at which the origin identity is tested. -/
def originArg (a : Fin N → F) : Fin (N + N) → F :=
  PCP.ABSSW.zeroGridOrigin a

/-- The point of `F^{N+N}` at which the graph identity is tested. -/
def graphArg (C : ArithCircuit F m N h k) (a : Fin N → F) : Fin (N + N) → F :=
  PCP.ABSSW.zeroGridGraphPoint
    (fun x i => MvPolynomial.eval x (PCP.ABSSW.zeroGridVanishingMap C.H i)) a

/-- The oracle query realizing the origin read. -/
def originQuery (C : ArithCircuit F m N h k) (a : Fin N → F) : Fin m → F :=
  fun i => MvPolynomial.eval (originArg a) (C.mcoord i)

/-- The oracle query realizing the graph read. -/
def graphQuery (C : ArithCircuit F m N h k) (a : Fin N → F) : Fin m → F :=
  fun i => MvPolynomial.eval (C.graphArg a) (C.mcoord i)

/-- The five query points: three assignment reads and two certificate reads. -/
def queryTuple (C : ArithCircuit F m N h k) (a : Fin N → F) : Fin (3 + 2) → (Fin m → F) :=
  Fin.append (C.wPoint a) ![C.originQuery a, C.graphQuery a]

/-- The verdict on the five answers: the two Corollary 2.10 identities, read at `a`. -/
def acceptTuple (C : ArithCircuit F m N h k) (a : Fin N → F) (y : Fin (3 + 2) → F) : Prop :=
  y (Fin.natAdd 3 0) = 0 ∧
    y (Fin.natAdd 3 1) =
      ∏ j : Fin 3, MvPolynomial.eval a (C.chiHat j) *
        (MvPolynomial.eval a (C.sHat j) - y (Fin.castAdd 2 j))

instance (C : ArithCircuit F m N h k) (a : Fin N → F) (y : Fin (3 + 2) → F) :
    Decidable (C.acceptTuple a y) := by
  unfold acceptTuple; infer_instance

end ArithCircuit

/-! ## The verifier -/

variable {m N h k r₂ : ℕ}

/-- **`V₂`**: on random string `R`, decode `R` to a point `a ∈ F^N`, read the assignment at
`w₁(a), w₂(a), w₃(a)` and the certificate at `(a,0)` and `(a, Z_H(a))`, and check Corollary
2.10's two identities at `a`. -/
def circuitVerifier (e : RandTape r₂ ≃ (Fin N → F)) :
    CircuitVerifier F (ArithCircuit F m N h k) m (3 + 2) r₂ where
  queries C R := C.queryTuple (e R)
  accept C R y := decide (C.acceptTuple (e R) y)
  Satisfies C P := C.ValidProof P

namespace ArithCircuit

/-! ### The transcript -/

theorem eval_assignPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (a : Fin N → F) (j : Fin 3) :
    MvPolynomial.eval a (C.assignPoly P j) = MvPolynomial.eval (C.wPoint a j) P := by
  rw [assignPoly, PCP.HarshaSudan.eval_bind₁']
  rfl

theorem eval_certPoly_originArg (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (a : Fin N → F) :
    MvPolynomial.eval (originArg a) (C.certPoly P) =
      MvPolynomial.eval (C.originQuery a) P := by
  rw [certPoly, PCP.HarshaSudan.eval_bind₁']
  rfl

theorem eval_certPoly_graphArg (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (a : Fin N → F) :
    MvPolynomial.eval (C.graphArg a) (C.certPoly P) =
      MvPolynomial.eval (C.graphQuery a) P := by
  rw [certPoly, PCP.HarshaSudan.eval_bind₁']
  rfl

theorem eval_originPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (a : Fin N → F) :
    MvPolynomial.eval a (C.originPoly P) = MvPolynomial.eval (C.originQuery a) P := by
  rw [originPoly, PCP.ABSSW.zeroGridOriginSubstitute_eval, ← eval_certPoly_originArg]
  rfl

theorem eval_gPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (a : Fin N → F) :
    MvPolynomial.eval a (C.gPoly P) =
      ∏ j : Fin 3, MvPolynomial.eval a (C.chiHat j) *
        (MvPolynomial.eval a (C.sHat j) - MvPolynomial.eval (C.wPoint a j) P) := by
  rw [gPoly, eval_algebraicClausePoly]
  exact Finset.prod_congr rfl fun j _ => by rw [eval_assignPoly]

theorem eval_graphPoly (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (a : Fin N → F) :
    MvPolynomial.eval a (C.graphPoly P) =
      MvPolynomial.eval (C.graphQuery a) P -
        ∏ j : Fin 3, MvPolynomial.eval a (C.chiHat j) *
          (MvPolynomial.eval a (C.sHat j) - MvPolynomial.eval (C.wPoint a j) P) := by
  rw [graphPoly, PCP.ABSSW.zeroGridGraphDifference_eval, eval_gPoly,
    ← eval_certPoly_graphArg]
  rfl

/-- The five answers of the honest oracle `P`. -/
theorem transcript_eq (e : RandTape r₂ ≃ (Fin N → F)) (C : ArithCircuit F m N h k)
    (R : RandTape r₂) (P : MvPolynomial (Fin m) F) :
    (circuitVerifier (m := m) (h := h) (k := k) e).transcript C R P =
      fun i => MvPolynomial.eval (C.queryTuple (e R) i) P :=
  rfl

/-- **The verdict, decoded.**  Acceptance on the answers of the oracle `P` is exactly Corollary
2.10's two identities *at the sampled point*. -/
theorem acceptTuple_transcript_iff (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (a : Fin N → F) :
    C.acceptTuple a (fun i => MvPolynomial.eval (C.queryTuple a i) P) ↔
      (MvPolynomial.eval a (C.originPoly P) = 0 ∧
        MvPolynomial.eval a (C.graphPoly P) = 0) := by
  have hw : ∀ j : Fin 3,
      C.queryTuple a (Fin.castAdd 2 j) = C.wPoint a j := fun j => by
    simp [queryTuple]
  have horigin : C.queryTuple a (Fin.natAdd 3 0) = C.originQuery a := by
    rw [queryTuple, Fin.append_right]; rfl
  have hgraph : C.queryTuple a (Fin.natAdd 3 1) = C.graphQuery a := by
    rw [queryTuple, Fin.append_right]; rfl
  rw [acceptTuple, horigin, hgraph]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [eval_originPoly]; exact h1, ?_⟩
    rw [eval_graphPoly, h2]
    refine sub_eq_zero_of_eq (Finset.prod_congr rfl fun j _ => ?_)
    rw [hw j]
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [← eval_originPoly]; exact h1, ?_⟩
    rw [eval_graphPoly] at h2
    rw [sub_eq_zero] at h2
    rw [h2]
    exact Finset.prod_congr rfl fun j _ => by rw [hw j]

end ArithCircuit

/-! ## Completeness (clause (2) of `V₂`'s completeness property) -/

theorem circuitVerifier_completeness (e : RandTape r₂ ≃ (Fin N → F))
    (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) (hP : C.ValidProof P)
    (R : RandTape r₂) :
    (circuitVerifier (m := m) (h := h) (k := k) e).accept C R
      ((circuitVerifier (m := m) (h := h) (k := k) e).transcript C R P) = true := by
  have h := (C.acceptTuple_transcript_iff P (e R)).2 ⟨hP.1 (e R), hP.2 (e R)⟩
  exact decide_eq_true h

/-! ## Degree bounds

The two tested polynomials have degree at most `6·max h d·k`; that number is the numerator of
the `poly(m,d,log|𝒞|)/|F|` of `V₂`'s soundness property. -/

/-- The degree bound `6·max h d·k` of the two tested polynomials: the numerator of `V₂`'s soundness
error. -/
def errorDegree (h d k : ℕ) : ℕ := 6 * max h d * k

namespace ArithCircuit

theorem totalDegree_certPoly_le (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) :
    (C.certPoly P).totalDegree ≤ P.totalDegree := by
  classical
  exact PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one C.mcoord C.mcoord_degree P

theorem totalDegree_assignPoly_le (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (j : Fin 3) : (C.assignPoly P j).totalDegree ≤ P.totalDegree := by
  classical
  exact PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one (C.wcoord j) (C.wcoord_degree j) P

theorem totalDegree_gPoly_le (C : ArithCircuit F m N h k) {d : ℕ}
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) :
    (C.gPoly P).totalDegree ≤ 6 * max h d :=
  algebraicClausePoly_totalDegree_le _ _ _
    (fun j => (C.chiHat_degree j).trans (le_max_left h d))
    (fun j => (C.sHat_degree j).trans (le_max_left h d))
    (fun j => (C.totalDegree_assignPoly_le P j).trans (hP.trans (le_max_right h d)))

theorem totalDegree_originPoly_le (C : ArithCircuit F m N h k) {d : ℕ}
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) :
    (C.originPoly P).totalDegree ≤ errorDegree h d k := by
  have h1 : (C.originPoly P).totalDegree ≤ d :=
    (PCP.ABSSW.zeroGridOriginSubstitute_totalDegree_le _).trans
      ((C.totalDegree_certPoly_le P).trans hP)
  refine h1.trans ?_
  have hk : 1 ≤ k := le_trans C.H_nonempty.card_pos C.H_card_le
  calc d ≤ 6 * max h d := by
        have := le_max_right h d
        omega
    _ ≤ 6 * max h d * k := Nat.le_mul_of_pos_right _ hk

theorem totalDegree_graphPoly_le (C : ArithCircuit F m N h k) {d : ℕ}
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) :
    (C.graphPoly P).totalDegree ≤ errorDegree h d k := by
  have hHcard : 1 ≤ C.H.card := C.H_nonempty.card_pos
  have hM : (C.certPoly P).totalDegree ≤ 6 * max h d := by
    refine ((C.totalDegree_certPoly_le P).trans hP).trans ?_
    have := le_max_right h d
    omega
  have hg : (C.gPoly P).totalDegree ≤ 6 * max h d := C.totalDegree_gPoly_le P hP
  have := PCP.ABSSW.zeroGridGraphDifference_totalDegree_le C.H hHcard (C.certPoly P)
    (C.gPoly P) hM hg
  exact this.trans (Nat.mul_le_mul_left _ C.H_card_le)

end ArithCircuit

/-! ## Soundness

If the oracle is not a valid proof, one of the two tested polynomials is nonzero, and the
verifier's whole acceptance event is contained in that polynomial's vanishing at a uniformly
random point of `F^N`.  Schwartz–Zippel then bounds the probability by `deg/|F|`. -/

theorem acceptanceProb_eq_pointProb (e : RandTape r₂ ≃ (Fin N → F))
    (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) :
    (circuitVerifier (m := m) (h := h) (k := k) e).acceptanceProb C P =
      Probability.eventProb (fun a : Fin N → F =>
        MvPolynomial.eval a (C.originPoly P) = 0 ∧
          MvPolynomial.eval a (C.graphPoly P) = 0) := by
  refine Probability.eventProb_equiv e _ _ ?_
  intro R
  constructor
  · intro hR
    exact (C.acceptTuple_transcript_iff P (e R)).1 (of_decide_eq_true hR)
  · intro hR
    exact decide_eq_true ((C.acceptTuple_transcript_iff P (e R)).2 hR)

/-- If the oracle fails to be a valid proof, one of the two tested polynomials is nonzero. -/
theorem exists_nonzero_of_not_validProof (C : ArithCircuit F m N h k)
    (P : MvPolynomial (Fin m) F) (hP : ¬ C.ValidProof P) :
    C.originPoly P ≠ 0 ∨ C.graphPoly P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hP ⟨fun a => by rw [hcon.1]; simp, fun a => by rw [hcon.2]; simp⟩

/-- **The Schwartz–Zippel bound on the event `V₂` tests.**  Stated for a uniformly random point
`a ∈ F^N`, so that it serves both the bijective decoding of `circuitVerifier` and the approximate
decoding of `tapeCircuitVerifier` below. -/
theorem pointProb_le {d : ℕ}
    (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) (hdeg : P.totalDegree ≤ d)
    (hP : ¬ C.ValidProof P) :
    Probability.eventProb (fun a : Fin N → F =>
        MvPolynomial.eval a (C.originPoly P) = 0 ∧
          MvPolynomial.eval a (C.graphPoly P) = 0) ≤
      (errorDegree h d k : ℝ) / (Fintype.card F : ℝ) := by
  rcases exists_nonzero_of_not_validProof C P hP with hne | hne
  · refine le_trans (Probability.eventProb_mono (E := fun a : Fin N → F =>
      MvPolynomial.eval a (C.originPoly P) = 0 ∧
        MvPolynomial.eval a (C.graphPoly P) = 0)
      (F := fun a : Fin N → F => MvPolynomial.eval a (C.originPoly P) = 0)
      (fun a ha => ha.1)) ?_
    exact PCP.mvPolynomial_zero_eventProb_le_degree_div_card _ hne
      (C.totalDegree_originPoly_le P hdeg)
  · refine le_trans (Probability.eventProb_mono (E := fun a : Fin N → F =>
      MvPolynomial.eval a (C.originPoly P) = 0 ∧
        MvPolynomial.eval a (C.graphPoly P) = 0)
      (F := fun a : Fin N → F => MvPolynomial.eval a (C.graphPoly P) = 0)
      (fun a ha => ha.2)) ?_
    exact PCP.mvPolynomial_zero_eventProb_le_degree_div_card _ hne
      (C.totalDegree_graphPoly_le P hdeg)

theorem circuitVerifier_soundness (e : RandTape r₂ ≃ (Fin N → F)) {d : ℕ}
    (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) (hdeg : P.totalDegree ≤ d)
    (hP : ¬ C.ValidProof P) :
    (circuitVerifier (m := m) (h := h) (k := k) e).acceptanceProb C P ≤
      (errorDegree h d k : ℝ) / (Fintype.card F : ℝ) := by
  rw [acceptanceProb_eq_pointProb]
  exact pointProb_le C P hdeg hP

/-! ## The `CircuitVerifier` interface -/

/-- **`V₂` has the completeness and soundness properties of Arora–Sudan's §B.2**, with soundness
error `6·max h d·k / |F|` against oracles of total degree at most `d`. -/
theorem circuitVerifier_spec (e : RandTape r₂ ≃ (Fin N → F)) (d : ℕ) :
    (circuitVerifier (m := m) (h := h) (k := k) e).Spec d
      ((errorDegree h d k : ℝ) / (Fintype.card F : ℝ)) where
  completeness := fun C P hP R => circuitVerifier_completeness e C P hP R
  soundness := fun C P hdeg hP => circuitVerifier_soundness e C P hdeg hP

/-- **A verifier with the `CircuitVerifier` interface of
`PCP.HarshaSudan.AroraSudan.Composition`**: there is a `V₂` satisfying `V₂.Spec d e₂` with
`e₂ = 6·max h d·k / |F|`.

The only hypothesis is the randomness count `2^{r₂} = |F|^N`: `V₂`'s random string has to encode
a uniform point of `F^N`, which is Arora–Sudan's "*it tosses a random string `R` of
length `O(log |C|)`*". -/
theorem exists_circuitVerifier_spec (d : ℕ)
    (hcard : Fintype.card (RandTape r₂) = (Fintype.card F) ^ N) :
    ∃ V₂ : CircuitVerifier F (ArithCircuit F m N h k) m (3 + 2) r₂,
      V₂.Spec d ((errorDegree h d k : ℝ) / (Fintype.card F : ℝ)) := by
  have hcard' : Fintype.card (RandTape r₂) = Fintype.card (Fin N → F) := by
    rw [hcard]; simp
  exact ⟨circuitVerifier (Fintype.equivOfCardEq hcard'), circuitVerifier_spec _ d⟩

/-! ## The interface over an arbitrary field

`exists_circuitVerifier_spec`'s hypothesis `2^{r₂} = |F|^N` forces `|F|` to be a power of two, which
is incompatible with the composition: step 4 of the composed verifier needs
`forcedCoord F (a₂+p)` injective (`forcedCoord_injective_of_charP`), i.e. `char F > a₂+p`, and the
anchor of step 2 is sampled from the `|F| − (a₂+p)` non-forced parameters.
See the module docstring.

The remedy is the one §B.2 already uses for its own sample space: decode the tape approximately,
by `exists_tapeSampler`, and pay `2^{-t}` in the soundness error.  Completeness is unaffected
because it holds at every random string and therefore under any decoding map. -/

/-- **`V₂` driven by an arbitrary decoding of its random tape.**  Identical to `circuitVerifier`
except that `samp` need not be a bijection — in particular `|F|^N` need not be a power of two. -/
def tapeCircuitVerifier (samp : RandTape r₂ → (Fin N → F)) :
    CircuitVerifier F (ArithCircuit F m N h k) m (3 + 2) r₂ where
  queries C R := C.queryTuple (samp R)
  accept C R y := decide (C.acceptTuple (samp R) y)
  Satisfies C P := C.ValidProof P

/-- **Completeness is sampler-independent.**  `Spec.completeness` is a statement about *every*
random string, and `ValidProof` says Corollary 2.10's identities hold at *every* point of `F^N`,
so the decoding map plays no role at all. -/
theorem tapeCircuitVerifier_completeness (samp : RandTape r₂ → (Fin N → F))
    (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) (hP : C.ValidProof P)
    (R : RandTape r₂) :
    (tapeCircuitVerifier (m := m) (h := h) (k := k) samp).accept C R
      ((tapeCircuitVerifier (m := m) (h := h) (k := k) samp).transcript C R P) = true :=
  decide_eq_true ((C.acceptTuple_transcript_iff P (samp R)).2 ⟨hP.1 (samp R), hP.2 (samp R)⟩)

/-- The sampled verifier's acceptance event, decoded: it is the pullback along `samp` of the
event `pointProb_le` bounds. -/
theorem tapeAcceptanceProb_eq_pullback (samp : RandTape r₂ → (Fin N → F))
    (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F) :
    (tapeCircuitVerifier (m := m) (h := h) (k := k) samp).acceptanceProb C P =
      Probability.eventProb (fun R : RandTape r₂ =>
        (fun a : Fin N → F =>
          MvPolynomial.eval a (C.originPoly P) = 0 ∧
            MvPolynomial.eval a (C.graphPoly P) = 0) (samp R)) := by
  refine le_antisymm (Probability.eventProb_mono fun R hR => ?_) (Probability.eventProb_mono fun R hR => ?_)
  · exact (C.acceptTuple_transcript_iff P (samp R)).1 (of_decide_eq_true hR)
  · exact decide_eq_true ((C.acceptTuple_transcript_iff P (samp R)).2 hR)

/-- **Soundness with an approximate sampler.**  The `2^{-t}` slack of `exists_tapeSampler` adds
directly to the Schwartz–Zippel error. -/
theorem tapeCircuitVerifier_soundness {samp : RandTape r₂ → (Fin N → F)} {t : ℕ}
    (hsamp : ∀ E : (Fin N → F) → Prop,
      Probability.eventProb (fun R : RandTape r₂ => E (samp R)) ≤ Probability.eventProb E + (1 : ℝ) / 2 ^ t)
    {d : ℕ} (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (hdeg : P.totalDegree ≤ d) (hP : ¬ C.ValidProof P) :
    (tapeCircuitVerifier (m := m) (h := h) (k := k) samp).acceptanceProb C P ≤
      (errorDegree h d k : ℝ) / (Fintype.card F : ℝ) + 1 / 2 ^ t := by
  rw [tapeAcceptanceProb_eq_pullback]
  refine (hsamp (fun a : Fin N → F =>
    MvPolynomial.eval a (C.originPoly P) = 0 ∧
      MvPolynomial.eval a (C.graphPoly P) = 0)).trans ?_
  have := pointProb_le C P hdeg hP
  linarith

/-- **The completeness and soundness properties for the sampled verifier.** -/
theorem tapeCircuitVerifier_spec {samp : RandTape r₂ → (Fin N → F)} {t : ℕ}
    (hsamp : ∀ E : (Fin N → F) → Prop,
      Probability.eventProb (fun R : RandTape r₂ => E (samp R)) ≤ Probability.eventProb E + (1 : ℝ) / 2 ^ t)
    (d : ℕ) :
    (tapeCircuitVerifier (m := m) (h := h) (k := k) samp).Spec d
      ((errorDegree h d k : ℝ) / (Fintype.card F : ℝ) + 1 / 2 ^ t) where
  completeness := fun C P hP R => tapeCircuitVerifier_completeness samp C P hP R
  soundness := fun C P hdeg hP => tapeCircuitVerifier_soundness hsamp C P hdeg hP

/-- **A verifier with the `CircuitVerifier` interface, with no arithmetic hypothesis on `|F|`.**

`exists_circuitVerifier_spec` assumed `2^{r₂} = |F|^N`, i.e. `|F|` a power of two, which the
composition's `forcedCoord` injectivity rules out.  Here `r₂` is instead *produced* by
`exists_tapeSampler`, together with the bound `r₂ ≤ ⌈log₂ |F|^N⌉ + t` that §B.2's randomness
accounting needs, and the sampling error `2^{-t}` is absorbed into `e₂`. -/
theorem exists_circuitVerifier_spec_tape (d t : ℕ) :
    ∃ (r₂ : ℕ) (V₂ : CircuitVerifier F (ArithCircuit F m N h k) m (3 + 2) r₂),
      r₂ ≤ Nat.clog 2 (Fintype.card F ^ N) + t ∧
      V₂.Spec d ((errorDegree h d k : ℝ) / (Fintype.card F : ℝ) + 1 / 2 ^ t) := by
  have : Nonempty (Fin N → F) := ⟨fun _ => 0⟩
  obtain ⟨r₂, samp, hr₂, hsamp⟩ :=
    PCP.HarshaSudan.AroraSudan.exists_tapeSampler (Fin N → F) t
  refine ⟨r₂, tapeCircuitVerifier (m := m) (h := h) (k := k) samp, ?_,
    tapeCircuitVerifier_spec hsamp d⟩
  simpa using hr₂

/-! ## The meaning of `Satisfies`

`ValidProof`, the `Satisfies` predicate of `circuitVerifier`, implies that the assignment encoded
by `P` satisfies `𝒞`: Corollary 2.10's two identities force `g_A` to vanish on the cube, which by
`algebraicClausePoly_eq_zero_iff` (Arora–Safra's vanishing condition) is satisfaction. -/

namespace ArithCircuit

/-- At a point `a` of the cube, `Z_H(a) = 0`, so the two certificate points `(a, 0)` and
`(a, Z_H(a))` of the zero-grid test coincide and a valid proof forces `g_A(a) = 0`. -/
theorem eval_gPoly_eq_zero_of_mem (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (hP : C.ValidProof P) (a : Fin N → F) (ha : ∀ i, a i ∈ C.H) :
    MvPolynomial.eval a (C.gPoly P) = 0 := by
  have hZ : C.graphArg a = originArg a :=
    PCP.ABSSW.zeroGridGraphPoint_eq_origin _ a
      (PCP.ABSSW.zeroGridVanishingMap_eval_eq_zero_of_forall_mem C.H a ha)
  have h2 : MvPolynomial.eval (C.graphArg a) (C.certPoly P) =
      MvPolynomial.eval a (C.gPoly P) := by
    have := hP.2 a
    rw [graphPoly, PCP.ABSSW.zeroGridGraphDifference_eval, sub_eq_zero] at this
    exact this
  have h1 : MvPolynomial.eval (originArg a) (C.certPoly P) = 0 := by
    have := hP.1 a
    rwa [originPoly, PCP.ABSSW.zeroGridOriginSubstitute_eval] at this
  rw [← h2, hZ, h1]

/-- **A valid proof encodes a satisfying assignment**: every clause `c` has a literal `j` with
`P(varLoc (var j c)) = pol j c`.  This makes `CircuitVerifier.Spec.soundness` for
`circuitVerifier` a statement about satisfiability. -/
theorem satisfies_of_validProof (C : ArithCircuit F m N h k) (P : MvPolynomial (Fin m) F)
    (hP : C.ValidProof P) (c : C.Clause) :
    ∃ j : Fin 3, MvPolynomial.eval (C.varLoc (C.var j c)) P = C.pol j c := by
  have ha : ∀ (c : C.Clause) (v : Fin 3 → C.Var) (j : Fin 3),
      MvPolynomial.eval (C.points c v) (C.assignPoly P j) = C.assign P (v j) := by
    intro c v j
    rw [assignPoly, PCP.HarshaSudan.eval_bind₁', C.wcoord_eval c v j]
    rfl
  have hzero : ∀ (c : C.Clause) (v : Fin 3 → C.Var),
      MvPolynomial.eval (C.points c v)
        (algebraicClausePoly C.chiHat C.sHat (C.assignPoly P)) = 0 := by
    intro c v
    exact C.eval_gPoly_eq_zero_of_mem P hP _ (fun i => C.points_mem c v i)
  exact (algebraicClausePoly_eq_zero_iff C.var C.pol (C.assign P)
    C.chiHat C.sHat (C.assignPoly P) C.points C.chiHat_eval C.sHat_eval ha).1 hzero c

/-! ### The converse: the certificate exists

A satisfying assignment makes `g_A` vanish on the cube, and Corollary 2.10 then supplies the
certificate of the same degree.  Combining that certificate and the assignment into one oracle
is the next step, `exists_validProof_of_satisfying`. -/

/-- **The certificate exists** for an oracle whose assignment satisfies every clause. -/
theorem exists_certificate (C : ArithCircuit F m N h k) {d : ℕ}
    (P : MvPolynomial (Fin m) F) (hdeg : P.totalDegree ≤ d)
    (hcover : ∀ a : Fin N → F, (∀ i, a i ∈ C.H) → ∃ c v, C.points c v = a)
    (hsat : ∀ c : C.Clause, ∃ j : Fin 3,
      MvPolynomial.eval (C.varLoc (C.var j c)) P = C.pol j c) :
    ∃ M : MvPolynomial (Fin (N + N)) F,
      M.totalDegree ≤ 6 * max h d ∧
      (∀ a : Fin N → F, MvPolynomial.eval (originArg a) M = 0) ∧
      (∀ a : Fin N → F, MvPolynomial.eval (C.graphArg a) M =
        MvPolynomial.eval a (C.gPoly P)) := by
  classical
  have hvanish : ∀ a : Fin N → F, (∀ i, a i ∈ C.H) →
      MvPolynomial.eval a (C.gPoly P) = 0 := by
    intro a ha
    obtain ⟨c, v, rfl⟩ := hcover a ha
    refine (algebraicClausePoly_eq_zero_iff C.var C.pol (C.assign P)
      C.chiHat C.sHat (C.assignPoly P) C.points C.chiHat_eval C.sHat_eval ?_).2 hsat c v
    intro c v j
    rw [assignPoly, PCP.HarshaSudan.eval_bind₁', C.wcoord_eval c v j]
    rfl
  obtain ⟨M, hMdeg, horigin, hgraph⟩ :=
    PCP.ABSSW.exists_zeroGridVanishingCertificate C.H C.H_nonempty (C.gPoly P) hvanish
  exact ⟨M, hMdeg.trans (C.totalDegree_gPoly_le P hdeg), horigin, hgraph⟩

/-! ### The padding step

Arora–Sudan's §B.2 writes "*strictly speaking some oracles may use more variables than the
others, but we pad the number of variables to the maximum amount*", and
Arora–Safra's proof has the corresponding split-encoding argument: the single
oracle `f_{p+1}` stores the assignment and the auxiliary proof in *different affine slices* of
`F^m`.  `Split` below is exactly that property of the readers, and `glue` realizes the gluing
`P = (1 − X_sel)·P₀ + X_sel·M̃`, which costs one extra degree.

`Split` is a condition on the *encoding data* of the statement — which coordinate of `F^m` is the
selector and where the certificate block sits — in the same spirit as `chiHat_eval`; it says
nothing about any oracle. -/

/-- **The split-encoding property of the readers**: a selector
coordinate `sel` that the three assignment readers set to `0` and the certificate reader sets to
`1`, and a certificate block `ι` that the certificate reader maps onto the `N+N` variables. -/
structure Split (C : ArithCircuit F m N h k) where
  /-- The selector coordinate of `F^m`. -/
  sel : Fin m
  /-- The certificate block of `F^m`. -/
  block : Fin (N + N) → Fin m
  /-- The assignment slice is `x_sel = 0`. -/
  wcoord_sel : ∀ j, C.wcoord j sel = 0
  /-- The certificate slice is `x_sel = 1`. -/
  mcoord_sel : C.mcoord sel = 1
  /-- On the certificate block the certificate reader is the identity. -/
  mcoord_block : ∀ t, C.mcoord (block t) = MvPolynomial.X t

/-- The glued oracle `P = (1 − X_sel)·P₀ + X_sel·M̃`. -/
def Split.glue {C : ArithCircuit F m N h k} (S : C.Split) (P₀ : MvPolynomial (Fin m) F)
    (M : MvPolynomial (Fin (N + N)) F) : MvPolynomial (Fin m) F :=
  (1 - MvPolynomial.X S.sel) * P₀ +
    MvPolynomial.X S.sel * MvPolynomial.rename S.block M

/-- The glued oracle reads the same assignment as `P₀`. -/
theorem Split.assignPoly_glue {C : ArithCircuit F m N h k} (S : C.Split)
    (P₀ : MvPolynomial (Fin m) F) (M : MvPolynomial (Fin (N + N)) F) (j : Fin 3) :
    C.assignPoly (S.glue P₀ M) j = C.assignPoly P₀ j := by
  simp [assignPoly, Split.glue, S.wcoord_sel j, MvPolynomial.bind₁_X_right]

/-- The glued oracle carries `M` as its certificate. -/
theorem Split.certPoly_glue {C : ArithCircuit F m N h k} (S : C.Split)
    (P₀ : MvPolynomial (Fin m) F) (M : MvPolynomial (Fin (N + N)) F) :
    C.certPoly (S.glue P₀ M) = M := by
  have hblock : MvPolynomial.bind₁ C.mcoord (MvPolynomial.rename S.block M) = M := by
    rw [MvPolynomial.bind₁_rename]
    have : (C.mcoord ∘ S.block) = MvPolynomial.X := by
      funext t; exact S.mcoord_block t
    rw [this, MvPolynomial.bind₁_X_left]
    rfl
  simp [certPoly, Split.glue, S.mcoord_sel, hblock, MvPolynomial.bind₁_X_right]

/-- The gluing costs one extra degree. -/
theorem Split.totalDegree_glue_le {C : ArithCircuit F m N h k} (S : C.Split)
    (P₀ : MvPolynomial (Fin m) F) (M : MvPolynomial (Fin (N + N)) F) {D : ℕ}
    (hP₀ : P₀.totalDegree ≤ D) (hM : M.totalDegree ≤ D) :
    (S.glue P₀ M).totalDegree ≤ D + 1 := by
  have hsel : (1 - MvPolynomial.X S.sel : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp
  have hleft : ((1 - MvPolynomial.X S.sel) * P₀ : MvPolynomial (Fin m) F).totalDegree ≤ D + 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := Nat.add_le_add hsel hP₀
    omega
  have hren : (MvPolynomial.rename S.block M).totalDegree ≤ D :=
    (MvPolynomial.totalDegree_rename_le _ _).trans hM
  have hright : (MvPolynomial.X S.sel * MvPolynomial.rename S.block M :
      MvPolynomial (Fin m) F).totalDegree ≤ D + 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hx : (MvPolynomial.X S.sel : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by simp
    have := Nat.add_le_add hx hren
    omega
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hleft hright)

/-- **The honest global oracle** (clause (2) of `V₂`'s completeness property).  From an oracle `P₀`
whose encoded assignment satisfies every clause, the split encoding produces a single oracle of
degree at most `6·max h d + 1` that reads the same assignment and is a *valid proof*, hence — by
`circuitVerifier_completeness` — is accepted on every random string. -/
theorem exists_validProof_of_satisfying (C : ArithCircuit F m N h k) (S : C.Split) {d : ℕ}
    (P₀ : MvPolynomial (Fin m) F) (hdeg : P₀.totalDegree ≤ d)
    (hcover : ∀ a : Fin N → F, (∀ i, a i ∈ C.H) → ∃ c v, C.points c v = a)
    (hsat : ∀ c : C.Clause, ∃ j : Fin 3,
      MvPolynomial.eval (C.varLoc (C.var j c)) P₀ = C.pol j c) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ 6 * max h d + 1 ∧
      (∀ j : Fin 3, C.assignPoly P j = C.assignPoly P₀ j) ∧
      C.ValidProof P := by
  obtain ⟨M, hMdeg, horigin, hgraph⟩ := C.exists_certificate P₀ hdeg hcover hsat
  refine ⟨S.glue P₀ M, ?_, S.assignPoly_glue P₀ M, ?_, ?_⟩
  · refine S.totalDegree_glue_le P₀ M ?_ hMdeg
    refine hdeg.trans ?_
    have := le_max_right h d
    omega
  · intro a
    rw [originPoly, PCP.ABSSW.zeroGridOriginSubstitute_eval, S.certPoly_glue]
    exact horigin a
  · intro a
    have hg : C.gPoly (S.glue P₀ M) = C.gPoly P₀ := by
      unfold gPoly
      congr 1
      funext j
      exact S.assignPoly_glue P₀ M j
    rw [graphPoly, PCP.ABSSW.zeroGridGraphDifference_eval, S.certPoly_glue, hg, sub_eq_zero]
    exact hgraph a

/-! ### Consistency of the field conditions

`ArithCircuit` has a long list of side conditions; the witness below shows they are jointly
satisfiable, so the theorems above are not vacuous.  It is the clause-free circuit on the padded
variable set `F^{2N+1}`, which also carries a `Split`. -/

/-- A clause-free arithmetized circuit on the padded variable set, with its split encoding.  Only
a consistency witness: it shows `ArithCircuit` and `Split` are inhabited. -/
def empty (N : ℕ) (h k : ℕ) (hk : 1 ≤ k) :
    ArithCircuit F (N + N + 1) N h k where
  Clause := Empty
  clauseFintype := inferInstance
  Var := Unit
  varFintype := inferInstance
  varDecEq := inferInstance
  varLoc := fun _ _ => 0
  var := fun _ c => c.elim
  pol := fun _ c => c.elim
  H := {0}
  H_nonempty := ⟨0, by simp⟩
  H_card_le := by simpa using hk
  chiHat := fun _ => 0
  sHat := fun _ => 0
  chiHat_degree := by simp
  sHat_degree := by simp
  wcoord := fun _ _ => 0
  wcoord_degree := by simp
  mcoord := Fin.lastCases 1 MvPolynomial.X
  mcoord_degree := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro t; simp
  points := fun c => c.elim
  points_mem := fun c => c.elim
  chiHat_eval_self := fun c => c.elim
  chiHat_eval_ne := fun c => c.elim
  sHat_eval := fun c => c.elim
  wcoord_eval := fun c => c.elim

/-- The clause-free witness is split-encoded. -/
def empty.split (N h k : ℕ) (hk : 1 ≤ k) : Split (empty (F := F) N h k hk) where
  sel := Fin.last (N + N)
  block := Fin.castSucc
  wcoord_sel := by intro j; rfl
  mcoord_sel := by simp [empty]
  mcoord_block := by intro t; simp [empty]

end ArithCircuit

end

end AroraSafra
end
end PCP.HarshaSudan
