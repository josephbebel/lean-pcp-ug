import PCP.BGHSV05.FieldCSP.LocalPredicate
import PCP.BGHSV05.Circuit.LangInhabited

/-!
# The §6.1 local predicate has nonempty accepting sets

This file belongs to the formalization of §6.1 of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Short PCPs Verifiable in Polylogarithmic Time* [BGHSV05].

`PCP.BGHSV04.MixedPCPPVerifier.weakRobustSoundness_of_soundness_of_nonempty_acceptingViews` derives
robust soundness from one extra hypothesis: at every explicit input and random string, *some* local
view is accepted and query-consistent.
`PCP.BGHSV04.MixedPCPPVerifier.acceptingViews_nonempty_of_completeness` discharges it wherever the
language fibre is nonempty. But robust soundness is quantified over `δ`-far implicit inputs, and at
a **rejecting** explicit input every implicit input is far, so the hypothesis is needed exactly
where completeness is unavailable.

This file supplies the witness for `PCP.BGHSV05.FieldCSP.fieldCSPAcceptLocal` directly. The
nonemptiness clause it proves is part of the conclusion of
`PCP.BGHSV05.exists_uniAlgCSP_mixedPCPPVerifier_logRandom`, which names the verifier `V` and states,
under hypotheses `hsome`/`hnone` on `P.extract`, that the set of accepted and query-compatible views
is nonempty; it is used in
`PCP.BGHSV05.exists_uniAlgCSP_binaryPCPPVerifier_logRandom_robustSoundness`.

## Why a witness exists at a rejecting input

A local view is not required to be *globally* consistent. `queryCompatible`
constrains only the **shape** of each answer (`Sum.inl` at input
queries, `Sum.inr` at proof queries) and says nothing about two query indices that address the
same proof position. So the accepting set is larger than the set of honest local views, and the
witness may be *locally consistent and globally inconsistent*: exactly the object the soundness
analysis of [BGHSV04a] has to rule out.

Concretely, the sampled value `b₀` is read at its own query index, separate from the `qB` block, so
it can be set to whatever the tail equation `b₀ = eval (Fin.cons (sampleValue r) a) P.C.poly`
demands, regardless of what the constraint child sees. If the two were forced equal, as they are
for an honest oracle, the witness would encode a satisfying assignment and could not exist at a
rejecting input. That is the difference between this lemma and completeness.

## Implementation notes

Everything here is indexed against
`fieldCSPQueryCount qA qB d = qA + (qB + (1 + (1 + (d + (1 + 1)))))`, a six-deep `Fin.addCases`
nest. The five outer blocks have symbolic widths and reduce by `Fin.addCases_left` /
`Fin.addCases_right`. The innermost `Fin (1 + 1)` block is split by `fin_cases` instead, because
`simp` normalises an index of that type to a numeral that the two case lemmas no longer match.

## The hypotheses

The two child predicates and the input condition are hypotheses (`hA`, `hB`, `hin` of
`fieldCSPAcceptLocal_nonempty`). They are properties of the Reed–Solomon PCPP children and of
the input test (the corrected condition (2) of Definition 6.1, ERRATA.md E7) respectively, not of
the §6.1 predicate analysed here.

* `hA`, `hB` hold by `PCP.BenSassonSudan.PCPPVerifier.exists_accept`: a codeword plus the proof
  `completeness` returns gives an accepted local view at every random string, so nonemptiness of the
  code suffices, and `PCP.BenSassonSudan.zero_mem_reedSolomonCode` supplies that for the
  Reed–Solomon child.
* `hin` depends on the CSP's extraction map. `fullFieldInputCondition`
  branches on the input point and demands
  `P.extract value = some bit` on one branch and `P.extract value = none` on another, so
  satisfiability needs `P.extract` to attain both. `UniAlgCSP.extract : 𝔽 → Option Bool` is an
  unconstrained structure field: its intended range is
  `{0,1} ∪ {⊥}`, but nothing forces `extract` to attain both kinds of value, so at the generality
  of `UniAlgCSP` the clause can fail. It is therefore taken as two hypotheses on the theorems that
  need it (alongside `hinput`/`haff`/`hdegreeSmall`), not added to `UniAlgCSP`, which has other
  instantiations. At the concrete instance, the CSP returned by `exists_inputGuardedUniAlgCSP_width`
  attains both `some` and `none` once `P` has a colour,
  because the extraction map of the guarded colouring `InputGuarded.coloring` is the second
  projection on `P.Color × Option Bool`. That map pairs a guard tag with an arbitrary colour and
  carries no information about *which* explicit-input position is probed, so the same `(v, b)`
  pair discharges `hin` at every position in the prefix branch of `fullFieldInputCondition`
  (`fullFieldInputCondition_satisfiable`).
-/

namespace PCP.BGHSV05
section

namespace FieldCSP

noncomputable section

open PCP.BGHSV04

/-- The canonical `answerBits`-wide encoding of a field element, as a mixed proof answer. -/
def encodeFieldAnswer {F : Type*} [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) (v : F) : PCP.BGHSV04.MixedQueryAnswer answerBits :=
  Sum.inr (PCP.BGHSV04.symbolBits (PCP.BGHSV04.fieldSymbolEncode hcard v))

theorem decodeMixedFieldAnswer_encodeFieldAnswer {F : Type*} [Fintype F] {answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits) (v : F) :
    decodeMixedFieldAnswer (F := F) (encodeFieldAnswer hcard v) = some v :=
  decodeMixedFieldAnswer_encode hcard v

/-- **The witness view**, factored out so that acceptance and query-compatibility can be proved
about the *same* object.

It is not an honest local view of any oracle (see the module docstring), so
`PCP.BGHSV04.MixedQueryPCPVerifier.localView_queryCompatible` does not apply to it and
compatibility is established directly in `fieldCSPWitness_queryCompatible`. -/
def fieldCSPWitness {t d qA qB answerBits : ℕ} {P : UniAlgCSP t d}
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (vA : Fin qA → P.𝔽) (vB : Fin qB → P.𝔽) (b₀ : P.𝔽) (aVals : Fin d → P.𝔽)
    (val : P.𝔽) (bit : Bool) :
    Fin (fieldCSPQueryCount qA qB d) → PCP.BGHSV04.MixedQueryAnswer answerBits :=
  Fin.addCases (fun j : Fin qA => encodeFieldAnswer hcard (vA j))
    (Fin.addCases (fun j : Fin qB => encodeFieldAnswer hcard (vB j))
      (Fin.addCases (fun _ : Fin 1 => encodeFieldAnswer hcard (0 : P.𝔽))
        (Fin.addCases (fun _ : Fin 1 => encodeFieldAnswer hcard b₀)
          (Fin.addCases (fun i : Fin d => encodeFieldAnswer hcard (aVals i))
            (fun j : Fin (1 + 1) =>
              if (j : ℕ) = 0 then encodeFieldAnswer hcard val
              else (Sum.inl bit : PCP.BGHSV04.MixedQueryAnswer answerBits))))))

/-- **The witness has the shape the query map demands.**

Every §6.1 query is a proof query except the very last, which is the input probe; the witness
answers `Sum.inr` at the first `fieldCSPQueryCount qA qB d - 1` indices and `Sum.inl` at the last,
so `queryCompatible` holds by construction.  Note this is a statement about *shapes only* — it does
not, and must not, force two indices addressing the same proof position to agree. -/
theorem fieldCSPWitness_queryCompatible {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type*} [Fintype Rand] [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (queryA : X → RA → Fin qA → S ⊕ PA) (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S) (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop) (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (x : X) (r : Rand) (vA : Fin qA → P.𝔽) (vB : Fin qB → P.𝔽) (b₀ : P.𝔽) (aVals : Fin d → P.𝔽)
    (val : P.𝔽) (bit : Bool) :
    (fieldCSPMixedQueryVerifier_withInputProbe (answerBits := answerBits) P queryA queryB
        randA randB samplePoint sampleValue neighborPoint inputPoint inputIndex
        inputCondition acceptA acceptB).queryCompatible x
      r (fieldCSPWitness hcard vA vB b₀ aVals val bit) := by
  intro j
  simp only [fieldCSPMixedQueryVerifier_withInputProbe, fieldCSPQuery, fieldCSPWitness]
  induction j using Fin.addCases with
  | left j => simp [encodeFieldAnswer]
  | right j =>
      induction j using Fin.addCases with
      | left j => simp [encodeFieldAnswer]
      | right j =>
          induction j using Fin.addCases with
          | left j => simp [encodeFieldAnswer]
          | right j =>
              induction j using Fin.addCases with
              | left j => simp [encodeFieldAnswer]
              | right j =>
                  induction j using Fin.addCases with
                  | left j => simp [encodeFieldAnswer]
                  | right j =>
                      -- The innermost `Fin (1 + 1)` block: `simp` normalises its index to a
                      -- numeral, after which `Fin.addCases_left`/`Fin.addCases_right` no longer
                      -- match. `fin_cases` enumerates it without normalisation (see the module
                      -- docstring).
                      fin_cases j <;> simp [encodeFieldAnswer, Fin.addCases]

/-- **The §6.1 local predicate accepts `fieldCSPWitness` itself.**

This is the named-witness form of `fieldCSPAcceptLocal_nonempty` below. An existential would hide
*which* view is accepted, so it could not be paired with `fieldCSPWitness_queryCompatible`, which
speaks about the named object.  The two together give one
view that is both accepted and query-compatible — see
`fieldCSPAcceptLocal_queryCompatible_nonempty`. -/
theorem fieldCSPAcceptLocal_fieldCSPWitness
    {t d qA qB answerBits : ℕ} {Rand RA RB : Type*}
    (P : UniAlgCSP t d)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (randA : Rand → RA) (randB : Rand → RB)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (sampleValue : Rand → P.𝔽)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (r : Rand) (vA : Fin qA → P.𝔽) (vB : Fin qB → P.𝔽) (val : P.𝔽) (bit : Bool)
    (hvA : acceptA (randA r) vA) (hvB : acceptB (randB r) vB)
    (hbit : inputCondition r val bit) :
    fieldCSPAcceptLocal P randA randB inputCondition sampleValue
      acceptA acceptB r
      (fieldCSPWitness hcard vA vB
        (MvPolynomial.eval (Fin.cons (sampleValue r) (fun _ : Fin d => (0 : P.𝔽))) P.C.poly)
        (fun _ : Fin d => (0 : P.𝔽)) val bit) := by
  classical
  unfold fieldCSPWitness
  have hdec : ∀ v : P.𝔽,
      decodeMixedFieldAnswer (F := P.𝔽) (answerBits := answerBits)
        (encodeFieldAnswer hcard v) = some v :=
    fun v => decodeMixedFieldAnswer_encode hcard v
  refine ⟨⟨vA, fun i => ?_, hvA⟩, ⟨vB, fun i => ?_, hvB⟩,
    (0 : P.𝔽), _, (fun _ : Fin d => (0 : P.𝔽)), val, ?_, ?_, fun i => ?_, ?_, rfl, ?_⟩
  · simpa using hdec (vA i)
  · simpa using hdec (vB i)
  · simpa using hdec 0
  · simpa using
      hdec (MvPolynomial.eval (Fin.cons (sampleValue r) (fun _ : Fin d => (0 : P.𝔽))) P.C.poly)
  · simpa using hdec 0
  · simpa using hdec val
  · simpa [decodeMixedInputAnswer_bool] using hbit

/-- **The §6.1 local predicate accepts some view, at every random string.**

The witness is assembled blockwise against the splitting
`qA + (qB + (1 + (1 + (d + (1 + 1)))))` of `fieldCSPQueryCount qA qB d`: the two child blocks carry
encodings of tuples the children accept, the sampled pair carries `a₀ = 0` and the `b₀` the tail
equation forces, the `d` neighbour slots carry `0`, and the last two slots carry a field value and
a bit satisfying the input condition.

`hA` and `hB` say the RS-PCPP child tests are satisfiable at the random strings they are handed, a
property of the Reed–Solomon PCPP children; `hin` says the input test (the corrected condition (2)
of Definition 6.1, ERRATA.md E7) is satisfiable in its two arguments. -/
theorem fieldCSPAcceptLocal_nonempty
    {t d qA qB answerBits : ℕ} {Rand RA RB : Type*}
    (P : UniAlgCSP t d)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (randA : Rand → RA) (randB : Rand → RB)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (sampleValue : Rand → P.𝔽)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop)
    (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (r : Rand)
    (hA : ∃ v : Fin qA → P.𝔽, acceptA (randA r) v)
    (hB : ∃ v : Fin qB → P.𝔽, acceptB (randB r) v)
    (hin : ∃ (val : P.𝔽) (bit : Bool), inputCondition r val bit) :
    ∃ w : Fin (fieldCSPQueryCount qA qB d) → PCP.BGHSV04.MixedQueryAnswer answerBits,
      fieldCSPAcceptLocal P randA randB inputCondition sampleValue
        acceptA acceptB r w := by
  classical
  obtain ⟨vA, hvA⟩ := hA
  obtain ⟨vB, hvB⟩ := hB
  obtain ⟨val, bit, hbit⟩ := hin
  -- the value the tail equation forces, at the all-zero neighbourhood
  set aVals : Fin d → P.𝔽 := fun _ => 0 with haVals
  set b₀ : P.𝔽 := MvPolynomial.eval (Fin.cons (sampleValue r) aVals) P.C.poly with hb₀
  refine ⟨Fin.addCases (fun j : Fin qA => encodeFieldAnswer hcard (vA j))
    (Fin.addCases (fun j : Fin qB => encodeFieldAnswer hcard (vB j))
      (Fin.addCases (fun _ : Fin 1 => encodeFieldAnswer hcard (0 : P.𝔽))
        (Fin.addCases (fun _ : Fin 1 => encodeFieldAnswer hcard b₀)
          (Fin.addCases (fun i : Fin d => encodeFieldAnswer hcard (aVals i))
            -- the last two slots are *not* an `Fin.addCases`: `simp` normalizes an index of
            -- `Fin (1 + 1)` to a numeral, after which `Fin.addCases_right` no longer matches.
            (fun j : Fin (1 + 1) =>
              if (j : ℕ) = 0 then encodeFieldAnswer hcard val
              else (Sum.inl bit : PCP.BGHSV04.MixedQueryAnswer answerBits)))))), ?_⟩
  have hdec : ∀ v : P.𝔽,
      decodeMixedFieldAnswer (F := P.𝔽) (answerBits := answerBits)
        (encodeFieldAnswer hcard v) = some v :=
    fun v => decodeMixedFieldAnswer_encode hcard v
  refine ⟨⟨vA, fun i => ?_, hvA⟩, ⟨vB, fun i => ?_, hvB⟩,
    (0 : P.𝔽), b₀, aVals, val, ?_, ?_, fun i => ?_, ?_, rfl, ?_⟩
  · simpa using hdec (vA i)
  · simpa using hdec (vB i)
  · simpa using hdec 0
  · simpa using hdec b₀
  · simpa using hdec (aVals i)
  · simpa using hdec val
  · simpa [decodeMixedInputAnswer_bool] using hbit

/-- **The §6.1 mixed verifier has a nonempty accepting-and-compatible view set, at every explicit
input and random string.**

This is the exact hypothesis of
`PCP.BGHSV04.MixedPCPPVerifier.weakRobustSoundness_of_soundness_of_nonempty_acceptingViews`.
The three hypotheses are not about the predicate analysed here: `hA`/`hB` concern the Reed–Solomon
PCPP children (discharged by `PCP.BenSassonSudan.PCPPVerifier.exists_accept`), and `hin` concerns
the input test of ERRATA.md E7 (discharged by
`PCP.BGHSV05.FieldCSP.fullFieldInputCondition_satisfiable` from two facts about the CSP's own
extraction map). -/
theorem fieldCSPAcceptLocal_queryCompatible_nonempty
    {X : Type*} {t d K qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type*} [Fintype Rand] [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (queryA : X → RA → Fin qA → S ⊕ PA) (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S) (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop) (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (hA : ∀ R : RA, ∃ v : Fin qA → P.𝔽, acceptA R v)
    (hB : ∀ R : RB, ∃ v : Fin qB → P.𝔽, acceptB R v)
    (hin : ∀ r : Rand, ∃ (val : P.𝔽) (bit : Bool), inputCondition r val bit)
    (x : X) (r : Rand) :
    Set.Nonempty
      {w | (fieldCSPMixedQueryVerifier_withInputProbe (K := K) (answerBits := answerBits) P
            queryA queryB randA randB samplePoint sampleValue neighborPoint inputPoint inputIndex
            inputCondition acceptA acceptB).acceptLocal x r w ∧
        (fieldCSPMixedQueryVerifier_withInputProbe (K := K) (answerBits := answerBits) P
            queryA queryB randA randB samplePoint sampleValue neighborPoint inputPoint inputIndex
            inputCondition acceptA acceptB).queryCompatible x r w} := by
  classical
  obtain ⟨vA, hvA⟩ := hA (randA r)
  obtain ⟨vB, hvB⟩ := hB (randB r)
  obtain ⟨val, bit, hbit⟩ := hin r
  refine ⟨fieldCSPWitness hcard vA vB
      (MvPolynomial.eval (Fin.cons (sampleValue r) (fun _ : Fin d => (0 : P.𝔽))) P.C.poly)
      (fun _ : Fin d => (0 : P.𝔽)) val bit, ?_, ?_⟩
  · exact fieldCSPAcceptLocal_fieldCSPWitness P hcard randA randB inputCondition
      sampleValue acceptA acceptB r vA vB val bit hvA hvB hbit
  · exact fieldCSPWitness_queryCompatible (K := K) P hcard queryA queryB randA randB
      samplePoint sampleValue neighborPoint inputPoint inputIndex inputCondition
      acceptA acceptB x r vA vB _ _ val bit

/-! ## A target-aware strengthening: `MixedLangInhabitedRel`

The §6.1 predicate's single `Sum.inl`-typed query is the input probe at the very last slot
(`fieldCSPQuery_input`), and it is the *only* one: every other slot answers `Sum.inr`. So
`PCP.BGHSV05.MixedLangInhabitedRel` at this verifier needs exactly one extra fact beyond
`fieldCSPAcceptLocal_queryCompatible_nonempty`'s own hypotheses: whenever the sampled `inputIndex r`
lands in the caller's target set `SI`, the chosen `bit` can be forced to `targetI (inputIndex r)`
instead of left free. -/

/-- **No other query slot answers `Sum.inl`, and the index is forced too.** The five outer blocks
of `fieldCSPQuery`'s nest all answer `Sum.inr`; only the innermost `Fin (1+1)` splits, and only its
second half is `Sum.inl`. So any `Sum.inl` answer at all is *the* input probe, at *the* sampled
index and *the* fixed slot `fieldCSPQuery_input` names. -/
theorem fieldCSPQuery_eq_inl_imp
    {X Rand RA RB S PA PB : Type*} {K qA qB d : ℕ}
    [Fintype S] [Fintype PA] [Fintype PB]
    (queryA : X → RA → Fin qA → S ⊕ PA) (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S) (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (x : X) (r : Rand) (j : Fin (fieldCSPQueryCount qA qB d)) (kk : Fin K)
    (hj : fieldCSPQuery queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x r j = Sum.inl kk) :
    kk = inputIndex r ∧
      j = Fin.natAdd qA (Fin.natAdd qB (Fin.natAdd 1 (Fin.natAdd 1
        (Fin.natAdd d (Fin.natAdd 1 (0 : Fin 1)))))) := by
  simp only [fieldCSPQuery] at hj
  induction j using Fin.addCases with
  | left j => simp at hj
  | right j =>
      induction j using Fin.addCases with
      | left j => simp at hj
      | right j =>
          induction j using Fin.addCases with
          | left j => simp at hj
          | right j =>
              induction j using Fin.addCases with
              | left j => simp at hj
              | right j =>
                  induction j using Fin.addCases with
                  | left j => simp at hj
                  | right j =>
                      fin_cases j <;> simp [Fin.addCases] at hj
                      exact ⟨hj.symm, rfl⟩

/-- **The §6.1 mixed verifier's `MixedLangInhabitedRel`, given a target-aware input-condition
hypothesis.** The hypothesis `hinTarget` strengthens `hin` of
`fieldCSPAcceptLocal_queryCompatible_nonempty`: there `hin : ∀ r, ∃ val bit, inputCondition r val
bit` already lets `bit` depend on `r`, hence on `inputIndex r`, and `hinTarget` aims that choice at
`targetI`. -/
theorem fieldCSPAcceptLocal_queryCompatible_nonemptyRel
    {X : Type} {t d K qA qB answerBits : ℕ}
    {Rand RA RB S PA PB : Type} [Fintype Rand] [Fintype S] [Fintype PA] [Fintype PB]
    (P : UniAlgCSP t d)
    (hcard : Fintype.card P.𝔽 ≤ 2 ^ answerBits)
    (queryA : X → RA → Fin qA → S ⊕ PA) (queryB : X → RB → Fin qB → S ⊕ PB)
    (randA : Rand → RA) (randB : Rand → RB)
    (samplePoint : Rand → S) (sampleValue : Rand → P.𝔽)
    (neighborPoint : Fin d → Rand → S)
    (inputPoint : Rand → S) (inputIndex : Rand → Fin K)
    (inputCondition : Rand → P.𝔽 → Bool → Prop)
    (acceptA : RA → (Fin qA → P.𝔽) → Prop) (acceptB : RB → (Fin qB → P.𝔽) → Prop)
    (hA : ∀ R : RA, ∃ v : Fin qA → P.𝔽, acceptA R v)
    (hB : ∀ R : RB, ∃ v : Fin qB → P.𝔽, acceptB R v)
    (hin : ∀ r : Rand, ∃ (val : P.𝔽) (bit : Bool), inputCondition r val bit)
    (SI : Set (Fin K)) (targetI : Fin K → Bool)
    (hinTarget : ∀ r : Rand, inputIndex r ∈ SI →
      ∃ val : P.𝔽, inputCondition r val (targetI (inputIndex r))) :
    MixedLangInhabitedRel
      (fieldCSPMixedQueryVerifier_withInputProbe (K := K) (answerBits := answerBits) P
        queryA queryB randA randB samplePoint sampleValue neighborPoint inputPoint inputIndex
        inputCondition acceptA acceptB) SI targetI := by
  classical
  intro x' r
  obtain ⟨vA, hvA⟩ := hA (randA r)
  obtain ⟨vB, hvB⟩ := hB (randB r)
  obtain ⟨val, bit, hbit, hbitTarget⟩ : ∃ (val : P.𝔽) (bit : Bool), inputCondition r val bit ∧
      (inputIndex r ∈ SI → bit = targetI (inputIndex r)) := by
    by_cases hmem : inputIndex r ∈ SI
    · obtain ⟨val, hval⟩ := hinTarget r hmem
      exact ⟨val, targetI (inputIndex r), hval, fun _ => rfl⟩
    · obtain ⟨val, bit, hbit⟩ := hin r
      exact ⟨val, bit, hbit, fun h => absurd h hmem⟩
  refine ⟨fieldCSPWitness hcard vA vB
      (MvPolynomial.eval (Fin.cons (sampleValue r) (fun _ : Fin d => (0 : P.𝔽))) P.C.poly)
      (fun _ : Fin d => (0 : P.𝔽)) val bit, ?_, ?_, ?_⟩
  · exact fieldCSPAcceptLocal_fieldCSPWitness P hcard randA randB inputCondition
      sampleValue acceptA acceptB r vA vB val bit hvA hvB hbit
  · exact fieldCSPWitness_queryCompatible (K := K) P hcard queryA queryB randA randB
      samplePoint sampleValue neighborPoint inputPoint inputIndex inputCondition
      acceptA acceptB x' r vA vB _ _ val bit
  · intro j kk hqj hkkS
    obtain ⟨hkkeq, hjeq⟩ :=
      fieldCSPQuery_eq_inl_imp queryA queryB randA randB samplePoint neighborPoint
        inputPoint inputIndex x' r j kk hqj
    subst hkkeq
    subst hjeq
    have hwitness :
        fieldCSPWitness hcard vA vB
            (MvPolynomial.eval (Fin.cons (sampleValue r) (fun _ : Fin d => (0 : P.𝔽))) P.C.poly)
            (fun _ : Fin d => (0 : P.𝔽)) val bit
          (Fin.natAdd qA (Fin.natAdd qB (Fin.natAdd 1 (Fin.natAdd 1
            (Fin.natAdd d (Fin.natAdd 1 (0 : Fin 1))))))) =
          Sum.inl bit := by
      simp only [fieldCSPWitness, Fin.addCases_right]
      norm_num [Fin.natAdd]
    rw [hwitness, hbitTarget hkkS]

end

end FieldCSP

end
end PCP.BGHSV05
