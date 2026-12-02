import PCP.HarshaSudan.MIPClass
import PCP.HarshaSudan.Inner.Verifier
import PCP.HarshaSudan.BitIndex

/-!
# Harsha–Sudan §4: composing an outer MIP verifier with the inner verifier

This file builds the composed verifier `V_out ∘ V_inner` of

> Harsha, Sudan, *Small PCPs with low query complexity* (ECCC TR00-061), §2.1 and §4.

> There is a natural way to compose a `p`-prover MIP verifier `V_out` with an inner verifier such
> as `V_inner` above so as to preserve perfect completeness. The number of queries issued by the
> composed verifier is exactly that of the inner verifier. The randomness is the sum of the
> randomness.

## What is built here

* `canonQuery` / `foldedRead` — the paper's folding implementation: "This is
  implemented by issuing only one of the queries `f` or `−f` for every `f` and inferring the other
  value, if needed by complementing it."  `foldedRead T` reads the table `T` only at canonical
  representatives and complements the answer for the non-canonical half, so `foldedRead T` is
  automatically `PCP.BoolCube.Folded` (`folded_foldedRead`).
* `composedProofIndex` — the composed PCP proof positions: one `A`-table entry per
  `(prover, outer question, canonical query)` and one `B`-table entry per
  `(outer random string, full-space query)`.
* `innerBits` / `innerBits_le` — the inner verifier's randomness cost, `O(2^{pa})`.
* `composedVerifier` — the composed `(r + innerBits p a, p + 7)`-restricted PCP verifier.
* `composed_completenessOne` — **composition preserves perfect completeness**.

## Sign conventions

§4 says the outer verifier "accepts if `C(a₁,…,a_p) = −1`", while Definition 3
(§2.1) says it "accepts `x` iff `C(a₁,…,a_p) = 1`".  The two are consistent **only**
after applying §4's declared convention, stated in the same sentence: "we
will assume all Boolean functions map to `{+1,−1}` with `−1` representing the logical true."  So
both phrasings denote the *same* event, "the outer verifier accepts"; only the numeric encoding of
`true` differs between §2.1 and §4.

The module `PCP.HarshaSudan.Inner.Verifier` notes that its `C x = true` is the complement of
`MIPClass`'s Definition 3 convention *as a number* (`+1` vs `−1`), and its
`SatSet C = {x | C x = true}` is the paper's `ℬ = {x | C(x) = −1}`, i.e. the set of *accepting*
answer tuples.  `MIPVerifier.accept φ R ans = true` also means "the outer verifier accepts".
Therefore the composition below takes the inner circuit to be
**`outerCircuit V φ R₁ := V.accept φ R₁`, with no negation**: the two sign flips
(`Definition 3: true ↦ +1 ↦ accept` and `§4: true ↦ −1 ↦ accept`) cancel, and what is
transported is the accept *event*, not the accept *numeral*.  This is the single place in the
composition where the convention matters.

## Formalization choices

* **The distinguished-point canonicalization.**  `canonQuery` picks the representative of
  `{f, −f}` whose value at the first encoded point is `false`.  Its domains—`Answer a`,
  `Fin p → Answer a`, and `Inner.SatSet C`—are finite and encodable.  `Encodable.fintypeEquivFin`
  ranks each finite universe by its encoding, so index zero selects a point without requiring a
  `LinearOrder` on any query space.  On an *empty* query space it is the identity; no folded
  table exists there at all (`Inner.false_of_folded_isEmpty`), and `folded_foldedRead`
  accordingly takes `Nonempty I` as a hypothesis.
* **`A`-tables are folded-indexed, `B`-tables are not.**  A query to `A_i` is a function
  `Answer a → Bool`, a type independent of the statement and randomness, so the `A`-table is
  indexed by canonical representatives only — literally the paper's halved table.  A query to `B`
  is a function `Inner.SatSet C → Bool`, whose *domain* depends on the circuit `C` and hence on
  `(φ, R₁)`, so it cannot index a statement-independent proof table.  `B`-queries are therefore
  keyed by their extension-by-`false` to the full answer space `(Fin p → Answer a) → Bool`
  (`extendQuery`), taken over *all* full-space queries.  Folding of the `B` oracle is unaffected:
  it is enforced by `foldedRead` on `Inner.SatSet C → Bool` *before* the key is formed, so
  `B(−g) = −B(g)` still holds identically (`folded_foldedRead`).  Only the proof length grows by a
  factor of two, and Lemma 6 constrains randomness and query count, not proof length.
* **Randomness decoding.**  `innerBits p a = p·2^a + 5·2^{pa}` bits are decoded into the inner
  verifier's randomness by `innerTapeEquiv`/`toInnerRand`: the first `p·2^a` bits give the truth
  tables of `f₁,…,f_p : 𝒜 → Bool`, and the last `5·2^{pa}` bits give five truth tables on the
  *full* answer space, restricted to `ℬ = Inner.SatSet C`.  Perfect completeness needs no
  distributional property of this decoding (honest long codes are accepted for *every* inner
  random string), so none is proved here; the fact that restriction of a uniform full-space table
  is a uniform `ℬ`-table is only needed for the soundness direction (module
  `PCP.HarshaSudan.Lemma6`).
-/

namespace PCP.HarshaSudan
section

open PCP
open PCP.HarshaSudan.Inner Probability

noncomputable section

/-! ## Folding: canonical queries and folded reads (§4) -/

variable {I : Type*} [Fintype I] [Encodable I]

/-- The value of `f` at the first encoded point of `I` (`false` when `I` is empty).  This bit
decides which of `f`, `−f` is the canonical representative of the pair. -/
def canonFlip (f : I → Bool) : Bool :=
  if h : Fintype.card I = 0 then false
  else f ((Encodable.fintypeEquivFin (α := I)).symm ⟨0, Nat.pos_of_ne_zero h⟩)

theorem canonFlip_eq_apply (h : Nonempty I) (f : I → Bool) :
    canonFlip f =
      f ((Encodable.fintypeEquivFin (α := I)).symm
        ⟨0, Fintype.card_pos_iff.mpr h⟩) := by
  have hcard : Fintype.card I ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr h)
  simp [canonFlip, hcard]

theorem canonFlip_of_not_nonempty (h : ¬ Nonempty I) (f : I → Bool) : canonFlip f = false := by
  have hcard : Fintype.card I = 0 := by
    by_contra hc
    exact h (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hc))
  simp [canonFlip, hcard]

/-- The canonical representative of the query pair `{f, −f}` (§4): the one whose
value at the distinguished point is `false`. -/
def canonQuery (f : I → Bool) : I → Bool :=
  if canonFlip f then PCP.BoolCube.neg f else f

theorem canonQuery_of_flip_false {f : I → Bool} (h : canonFlip f = false) : canonQuery f = f := by
  simp [canonQuery, h]

theorem canonQuery_of_flip_true {f : I → Bool} (h : canonFlip f = true) :
    canonQuery f = PCP.BoolCube.neg f := by
  simp [canonQuery, h]

theorem canonQuery_eq_self_or_neg (f : I → Bool) :
    canonQuery f = f ∨ canonQuery f = PCP.BoolCube.neg f := by
  cases h : canonFlip f
  · exact Or.inl (canonQuery_of_flip_false h)
  · exact Or.inr (canonQuery_of_flip_true h)

theorem canonFlip_neg (h : Nonempty I) (f : I → Bool) :
    canonFlip (PCP.BoolCube.neg f) = !(canonFlip f) := by
  rw [canonFlip_eq_apply h, canonFlip_eq_apply h]
  rfl

@[simp] theorem canonFlip_canonQuery (f : I → Bool) : canonFlip (canonQuery f) = false := by
  by_cases hI : Nonempty I
  · cases h : canonFlip f
    · rw [canonQuery_of_flip_false h]; exact h
    · rw [canonQuery_of_flip_true h, canonFlip_neg hI, h]
      rfl
  · exact canonFlip_of_not_nonempty hI _

@[simp] theorem canonQuery_idem (f : I → Bool) : canonQuery (canonQuery f) = canonQuery f :=
  canonQuery_of_flip_false (canonFlip_canonQuery f)

theorem canonQuery_neg (f : I → Bool) :
    canonQuery (PCP.BoolCube.neg f) = canonQuery f := by
  by_cases hI : Nonempty I
  · have hn := canonFlip_neg hI f
    cases h : canonFlip f
    · rw [h] at hn
      rw [canonQuery_of_flip_true (by simpa using hn), canonQuery_of_flip_false h]
      funext x
      simp [PCP.BoolCube.neg]
    · rw [h] at hn
      rw [canonQuery_of_flip_false (by simpa using hn), canonQuery_of_flip_true h]
  · have hI' : IsEmpty I := not_nonempty_iff.mp hI
    funext x
    exact IsEmpty.elim hI' x

/-- Canonical query representatives: the halved query table the paper's folding uses
(§4). -/
abbrev CanonQ (I : Type*) [Fintype I] [Encodable I] : Type _ :=
  {g : I → Bool // canonQuery g = g}

/-- The canonical representative of `f`, as an element of `CanonQ I`. -/
def canonOf (f : I → Bool) : CanonQ I := ⟨canonQuery f, canonQuery_idem f⟩

/-- A **folded read** of a table `T` indexed by canonical queries (§4): issue only
the canonical one of `f`, `−f`, and complement the answer when `f` was not the canonical one. -/
def foldedRead (T : CanonQ I → Bool) (f : I → Bool) : Bool :=
  Bool.xor (canonFlip f) (T (canonOf f))

/-- Every folded read is folded, i.e. `T(−f) = −T(f)` (§4). -/
theorem folded_foldedRead (hI : Nonempty I) (T : CanonQ I → Bool) :
    PCP.BoolCube.Folded (foldedRead T) := by
  intro x
  have hkey : canonOf (PCP.BoolCube.neg x) = canonOf x :=
    Subtype.ext (canonQuery_neg x)
  unfold foldedRead
  rw [hkey, canonFlip_neg hI]
  cases canonFlip x <;> cases T (canonOf x) <;> rfl

/-- Reading an *honest long code* through a folded read returns the honest value: if the table
holds the evaluations `k ↦ k(y)`, the folded read of any `f` is `f(y)`. -/
theorem foldedRead_eval (y : I) (f : I → Bool) :
    foldedRead (fun k : CanonQ I => k.1 y) f = f y := by
  show Bool.xor (canonFlip f) (canonQuery f y) = f y
  cases h : canonFlip f
  · rw [canonQuery_of_flip_false h]
    cases f y <;> rfl
  · rw [canonQuery_of_flip_true h]
    show Bool.xor true (!(f y)) = f y
    cases f y <;> rfl

/-! ## The inner verifier's randomness (§2.1) -/

/-- The inner verifier's randomness cost in bits: `p·2^a` bits for the truth tables of
`f₁,…,f_p : 𝒜 → Bool` and `5·2^{pa}` bits for the five full-space tables restricted to `ℬ`
(steps 1–2, §4).  This is `O(2^{pa})`, matching Lemma 6's
`r + O(2^{pa})` (§2.1). -/
def innerBits (p a : ℕ) : ℕ := p * 2 ^ a + 5 * 2 ^ (p * a)

theorem innerBits_le (p a : ℕ) (hp : 1 ≤ p) : innerBits p a ≤ (p + 5) * 2 ^ (p * a) := by
  have h1 : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  have h2 : (2 : ℕ) ^ a ≤ 2 ^ (p * a) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : p * 2 ^ a ≤ p * 2 ^ (p * a) := Nat.mul_le_mul_left p h2
  have h4 : (p + 5) * 2 ^ (p * a) = p * 2 ^ (p * a) + 5 * 2 ^ (p * a) := by ring
  unfold innerBits
  omega

/-- The inner verifier's random tape, decoded: the `p` tables `f₁,…,f_p` and five tables on the
full answer space (to be restricted to `ℬ`). -/
abbrev InnerTape (p a : ℕ) : Type :=
  (Fin p × Answer a → Bool) × (Fin 5 × (Fin p → Answer a) → Bool)

theorem card_fs_index (p a : ℕ) : Fintype.card (Fin p × Answer a) = p * 2 ^ a := by
  simp

theorem card_bs_index (p a : ℕ) :
    Fintype.card (Fin 5 × (Fin p → Answer a)) = 5 * 2 ^ (p * a) := by
  simp [← pow_mul, Nat.mul_comm]

/-- The decoding of an `innerBits p a`-bit tape into the inner verifier's random tables. -/
def innerTapeEquiv (p a : ℕ) : RandTape (innerBits p a) ≃ InnerTape p a :=
  (splitTape (p * 2 ^ a) (5 * 2 ^ (p * a))).trans
    (Equiv.prodCongr
      (Equiv.arrowCongr (fsIndex p a) (Equiv.refl Bool))
      (Equiv.arrowCongr (bsIndex p a) (Equiv.refl Bool)))

/-- The `fᵢ(x)` table bit is read from the first split-tape block at its explicit product index. -/
theorem innerTapeEquiv_fs_coordinate (p a : ℕ) (R : RandTape (innerBits p a))
    (i : Fin p) (x : Answer a) :
    (innerTapeEquiv p a R).1 (i, x) =
      R (Fin.castAdd (5 * 2 ^ (p * a)) ((fsIndex p a).symm (i, x))) := by
  change R (finSumFinEquiv (Sum.inl ((fsIndex p a).symm (i, x)))) = _
  rfl

/-- A bit in one of the five full-answer tables is read from the second split-tape block at its
explicit product index. -/
theorem innerTapeEquiv_bs_coordinate (p a : ℕ) (R : RandTape (innerBits p a))
    (j : Fin 5) (x : Fin p → Answer a) :
    (innerTapeEquiv p a R).2 (j, x) =
      R (Fin.natAdd (p * 2 ^ a) ((bsIndex p a).symm (j, x))) := by
  change R (finSumFinEquiv (Sum.inr ((bsIndex p a).symm (j, x)))) = _
  rfl

/-- The inner verifier's random choices (steps 1–2, §4), read off a decoded
tape: the five `ℬ`-queries are the full-space tables restricted to `ℬ`. -/
def toInnerRand {p a : ℕ} (C : (Fin p → Answer a) → Bool) (t : InnerTape p a) :
    InnerRand C where
  fs := fun i x => t.1 (i, x)
  f := fun x => t.2 (0, x.1)
  g₁ := fun x => t.2 (1, x.1)
  g₂ := fun x => t.2 (2, x.1)
  h₁ := fun x => t.2 (3, x.1)
  h₂ := fun x => t.2 (4, x.1)

/-! ## The composed proof table -/

/-- The composed verifier's proof positions (§4): one folded `A`-table per
`(prover, outer question)` and one `B`-table per outer random string.  See the module docstring
for why the `B`-tables are keyed by full-space queries. -/
abbrev composedProofIndex (p : ℕ) (Question : Type*) (r a : ℕ) : Type _ :=
  (Fin p × Question × CanonQ (Answer a)) ⊕ (RandTape r × ((Fin p → Answer a) → Bool))

/-- The composed proof length. -/
def composedProofSize (p : ℕ) (Question : Type*) [Fintype Question] (r a : ℕ) : ℕ :=
  Fintype.card (composedProofIndex p Question r a)

/-- Proof positions, as `Fin`-indices. -/
def composedPos (p : ℕ) (Question : Type*) [Fintype Question] (r a : ℕ) :
    composedProofIndex p Question r a ≃ Fin (composedProofSize p Question r a) :=
  Fintype.equivFin _

/-- One bit of the composed proof table. -/
def readBit {p : ℕ} {Question : Type*} [Fintype Question] {r a : ℕ}
    (π : QueryProof (composedProofSize p Question r a) 1)
    (idx : composedProofIndex p Question r a) : Bool :=
  finTwoEquiv (π (composedPos p Question r a idx))

/-! ## The inner verifier's queries in the composed verifier -/

variable {p : ℕ} {Stmt Question : Type*} [Fintype Question] {r a : ℕ}

/-- The circuit `C` the outer verifier hands the inner verifier (§4).  No negation
is applied: see the module docstring's errata discussion. -/
def outerCircuit (V : MIPVerifier p Stmt Question r a) (φ : Stmt) (R₁ : RandTape r) :
    (Fin p → Answer a) → Bool :=
  V.accept φ R₁

/-- The seven `B`-queries in the order they are read (step 4, §4):
`f, g₁, g₂, h₁, h₂, g, h`. -/
def bQueries {p a : ℕ} (C : (Fin p → Answer a) → Bool) (ρ : InnerRand C) :
    Fin 7 → (SatSet C → Bool) :=
  ![ρ.f, ρ.g₁, ρ.g₂, ρ.h₁, ρ.h₂, gQuery C ρ, hQuery C ρ]

/-- Extend a query on `ℬ` to the full answer space by `false` outside `ℬ`.  Used only as a
*key* into the `B`-table; the folding correction has already been applied by `foldedRead`. -/
def extendQuery {p a : ℕ} (C : (Fin p → Answer a) → Bool) (g : SatSet C → Bool) :
    (Fin p → Answer a) → Bool :=
  fun x => if h : C x = true then g ⟨x, h⟩ else false

/-- The oracles `A₁,…,A_p, B` served by a composed proof table on outer randomness `R₁`, read
foldedly (§4). -/
def proofOracles (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (π : QueryProof (composedProofSize p Question r a) 1) (R₁ : RandTape r) :
    Oracles (outerCircuit V φ R₁) where
  A := fun i => foldedRead (fun k => readBit π (Sum.inl (i, V.query φ R₁ i, k)))
  B := foldedRead (fun k : CanonQ (SatSet (outerCircuit V φ R₁)) =>
    readBit π (Sum.inr (R₁, extendQuery _ k.1)))

/-- The outer random string: the first `r` bits of a composed random string. -/
def outerRand (R : RandTape (r + innerBits p a)) : RandTape r :=
  (splitTape r (innerBits p a) R).1

/-- The inner verifier's random choices, decoded from the last `innerBits p a` bits of a composed
random string. -/
def innerRandOf (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r + innerBits p a)) : InnerRand (outerCircuit V φ (outerRand R)) :=
  toInnerRand _ (innerTapeEquiv p a (splitTape r (innerBits p a) R).2)

/-- The composed verifier's `p + 7` proof positions on a given random string. -/
def queryIndex (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r + innerBits p a)) : Fin p ⊕ Fin 7 → composedProofIndex p Question r a :=
  Sum.elim
    (fun i => Sum.inl (i, V.query φ (outerRand R) i, canonOf ((innerRandOf V φ R).fs i)))
    (fun k => Sum.inr (outerRand R,
      extendQuery _ (canonQuery (bQueries _ (innerRandOf V φ R) k))))

/-- The composed verifier's `p + 7` folding corrections on a given random string. -/
def queryFlip (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (R : RandTape (r + innerBits p a)) : Fin p ⊕ Fin 7 → Bool :=
  Sum.elim
    (fun i => canonFlip ((innerRandOf V φ R).fs i))
    (fun k => canonFlip (bQueries _ (innerRandOf V φ R) k))

/-- `∏_{i} b i` in the `Bool`/xor encoding, matching `PCP.HarshaSudan.Inner.yProduct`. -/
def xorProd {n : ℕ} (b : Fin n → Bool) : Bool :=
  (List.finRange n).foldr (fun i acc => Bool.xor (b i) acc) false

theorem yProduct_eq_xorProd {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    {C : (Fin p → 𝒜) → Bool} (O : Oracles C) (ρ : InnerRand C) :
    yProduct O ρ = xorProd (yBit O ρ) := rfl

/-- The inner verifier's accept condition (step 5, §4) as a predicate on the `p+7`
read bits `y₁,…,y_p` (`Sum.inl`) and `w, u₁, u₂, v₁, v₂, z₁, z₂` (`Sum.inr 0,…,6`). -/
def innerAcceptCond {p : ℕ} (bits : Fin p ⊕ Fin 7 → Bool) : Prop :=
  Bool.xor (bits (Sum.inr 0)) (xorProd (fun i => bits (Sum.inl i)))
      = Bool.xor (bits (Sum.inr 1) && bits (Sum.inr 2)) (bits (Sum.inr 5)) ∧
    Bool.xor (bits (Sum.inr 0)) (xorProd (fun i => bits (Sum.inl i)))
      = Bool.xor (bits (Sum.inr 3) && bits (Sum.inr 4)) (bits (Sum.inr 6))

/-- The `p + 7` bits the inner verifier reads off a given oracle triple. -/
def oracleBits {p a : ℕ} {C : (Fin p → Answer a) → Bool} (O : Oracles C) (ρ : InnerRand C) :
    Fin p ⊕ Fin 7 → Bool :=
  Sum.elim (fun i => O.A i (ρ.fs i)) (fun k => O.B (bQueries C ρ k))

theorem innerAcceptCond_oracleBits {p a : ℕ} {C : (Fin p → Answer a) → Bool}
    (O : Oracles C) (ρ : InnerRand C) :
    innerAcceptCond (oracleBits O ρ) ↔ accepts O ρ := Iff.rfl

/-! ## The composed verifier (§4) -/

/-- The composed verifier `V_out ∘ V_inner` (§4): its query complexity is exactly
the inner verifier's `p + 7`, and its randomness is the sum `r + innerBits p a` of the two
verifiers' randomness.  `validProof` is `True`: completeness and soundness are stated against an
external language, as in the module `PCP.HarshaSudan.PCPClass`. -/
def composedVerifier (V : MIPVerifier p Stmt Question r a) :
    QueryPCPVerifier Stmt (composedProofSize p Question r a) 1 (p + 7)
      (RandTape (r + innerBits p a)) where
  query := fun φ R j =>
    composedPos p Question r a (queryIndex V φ R (finSumFinEquiv.symm j))
  acceptLocal := fun φ R answers =>
    innerAcceptCond (fun s : Fin p ⊕ Fin 7 =>
      Bool.xor (queryFlip V φ R s) (finTwoEquiv (answers (finSumFinEquiv s))))
  validProof := fun _ _ => True

/-- The composed verifier accepts exactly when the inner verifier accepts against the oracles
served by the proof table. -/
theorem composedVerifier_accepts_iff (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (π : QueryProof (composedProofSize p Question r a) 1)
    (R : RandTape (r + innerBits p a)) :
    (composedVerifier V).accepts φ π R ↔
      accepts (proofOracles V φ π (outerRand R)) (innerRandOf V φ R) := by
  rw [← innerAcceptCond_oracleBits]
  unfold QueryPCPVerifier.accepts QueryPCPVerifier.localView composedVerifier
  simp only [Equiv.symm_apply_apply]
  rfl

/-! ## Perfect completeness (§4) -/

/-- The honest composed proof for a strategy profile: every `A`-table holds the long code of the
prover's answer, every `B`-table the long code of the outer answer tuple. -/
def honestBit (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat : MIPVerifier.Provers p Question a) : composedProofIndex p Question r a → Bool :=
  Sum.elim (fun t => t.2.2.1 (strat t.1 t.2.1))
    (fun t => t.2 (fun i => strat i (V.query φ t.1 i)))

/-- The honest composed proof table. -/
def honestProof (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat : MIPVerifier.Provers p Question a) :
    QueryProof (composedProofSize p Question r a) 1 :=
  fun n => finTwoEquiv.symm (honestBit V φ strat ((composedPos p Question r a).symm n))

theorem readBit_honestProof (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat : MIPVerifier.Provers p Question a) (idx : composedProofIndex p Question r a) :
    readBit (honestProof V φ strat) idx = honestBit V φ strat idx := by
  unfold readBit honestProof
  simp

/-- On outer randomness for which the outer verifier accepts, the honest composed proof serves
honest long codes, hence the inner verifier accepts on *every* inner random string
(§4). -/
theorem composedVerifier_accepts_of_outer (V : MIPVerifier p Stmt Question r a) (φ : Stmt)
    (strat : MIPVerifier.Provers p Question a) (R : RandTape (r + innerBits p a))
    (hR : V.accepts φ strat (outerRand R)) :
    (composedVerifier V).accepts φ (honestProof V φ strat) R := by
  classical
  set R₁ := outerRand R with hR₁
  set C := outerCircuit V φ R₁ with hC
  have hCx : C (fun i => strat i (V.query φ R₁ i)) = true := hR
  set x : SatSet C := ⟨fun i => strat i (V.query φ R₁ i), hCx⟩ with hx
  rw [composedVerifier_accepts_iff]
  refine accepts_of_longCode x _ ?_ ?_ _
  · intro i f
    show foldedRead (fun k => readBit (honestProof V φ strat) (Sum.inl (i, V.query φ R₁ i, k))) f
      = f (x.1 i)
    have htab : (fun k : CanonQ (Answer a) =>
        readBit (honestProof V φ strat) (Sum.inl (i, V.query φ R₁ i, k)))
        = fun k : CanonQ (Answer a) => k.1 (strat i (V.query φ R₁ i)) := by
      funext k
      rw [readBit_honestProof]
      rfl
    rw [htab]
    exact foldedRead_eval _ f
  · intro g
    show foldedRead (fun k : CanonQ (SatSet C) =>
        readBit (honestProof V φ strat) (Sum.inr (R₁, extendQuery C k.1))) g = g x
    have htab : (fun k : CanonQ (SatSet C) =>
        readBit (honestProof V φ strat) (Sum.inr (R₁, extendQuery C k.1)))
        = fun k : CanonQ (SatSet C) => k.1 x := by
      funext k
      rw [readBit_honestProof]
      show extendQuery C k.1 (fun i => strat i (V.query φ R₁ i)) = k.1 x
      simp only [extendQuery, dite_eq_left_of_eq_true (eq_true hCx)]
      rfl
    rw [htab]
    exact foldedRead_eval x g

/-- Restricting a composed random string to its outer half preserves uniform event probability. -/
theorem eventProb_outerRand {r m : ℕ} (E : RandTape r → Prop) :
    eventProb (fun R : RandTape (r + m) => E ((splitTape r m R).1)) = eventProb E := by
  rw [eventProb_equiv (splitTape r m)
    (fun R : RandTape (r + m) => E ((splitTape r m R).1)) (fun q => E q.1) (fun _ => Iff.rfl)]
  exact eventProb_fst_eq E

/-- **Composition preserves perfect completeness** (§4). -/
theorem composed_completenessOne (V : MIPVerifier p Stmt Question r a) {L : Stmt → Prop}
    (hc : V.CompletenessAtLeast 1 L) :
    CompletenessAtLeast (composedVerifier V) 1 L := by
  intro φ hφ
  obtain ⟨strat, hstrat⟩ := hc φ hφ
  refine ⟨honestProof V φ strat, le_trans hstrat ?_⟩
  have hmono :
      eventProb (fun R : RandTape (r + innerBits p a) =>
          V.accepts φ strat ((splitTape r (innerBits p a) R).1))
        ≤ eventProb (fun R : RandTape (r + innerBits p a) =>
          (composedVerifier V).accepts φ (honestProof V φ strat) R) :=
    eventProb_mono fun R hR => composedVerifier_accepts_of_outer V φ strat R hR
  rw [eventProb_outerRand (fun R₁ => V.accepts φ strat R₁)] at hmono
  exact hmono

end

end
end PCP.HarshaSudan
