import PCP.GoldreichSudan.InnerVerifier.Linear
import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.ABSSW.BooleanBLR

/-!
# Goldreich–Sudan §5.3, Lemma 5.5 — the Hadamard-based linear inner verifier

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes a corrected version of **Lemma 5.5** and its proof: for every pair of
integers `p, ℓ` there is an
`(F₂, (p,ℓ) → (3p+1,1), ½, γ)`-linear inner verifier, with encoding length `2^ℓ`, proof length
`2^{pℓ}`, and randomness `2pℓ`. The printed `p+1`-query verifier is also formalized below;
`PCP/GoldreichSudan/ERRATA.md` E36 records why its augmented-soundness claim is false.

The construction is the innermost verifier of Arora et al. (reference [1] of the paper),
specialized to linear conditions; BLR is the Blum–Luby–Rubinfeld linearity test:

* `E` is the Hadamard encoding of `x ∈ F₂^ℓ`, a table indexed by `q ∈ F₂^ℓ` holding `⟨q, x⟩`;
* `P(L, x₁, …, x_p)` is the Hadamard encoding of the concatenated vector `(x₁,…,x_p) ∈ F₂^{pℓ}`;
* the printed `Verdict` samples `q₁, …, q_p ∈ F₂^ℓ` and a vector `v` in the row space of `M` — a
  random linear combination `v = cᵀM` of the rows — and checks
  `(X₁)_{q₁} ⊕ ⋯ ⊕ (X_p)_{q_p} = (X_{p+1})_{(q₁,…,q_p) ⊕ v}`.
* the corrected `Verdict` additionally uses the already sampled `(q,c)` as an independent BLR
  pair for every input table, querying `X_i(q_i)`, `X_i(c_i)`, and `X_i(q_i+c_i)`. All BLR
  equations and the original consistency equation form one homogeneous linear condition.

## The randomness count of Lemma 5.5

Lemma 5.5 claims randomness `2pℓ`. Sampling `q₁,…,q_p ∈ F₂^ℓ` costs `pℓ` bits; sampling a random
linear combination of the `pℓ` rows of `M ∈ F₂^{pℓ × pℓ}` costs one bit per row, i.e. a further
`pℓ` bits. Total `2pℓ`. Formally: `HadRand p ℓ` has cardinality `2^{2pℓ}`, proved in
`card_hadRand`, and `lemma55` records it.

## Modeling choices

* `v` is *data*, namely the coefficient vector `c ∈ F₂^{pℓ}` of the combination, rather than an
  element of the row space chosen by an opaque uniform distribution over that subspace. The paper
  says "a random linear combination of the rows of `M`", which is literally sampling `c`; note
  that this is *not* the same as sampling uniformly from the row space when `M` has dependent
  rows, but it is what Goldreich and Sudan's randomness count `2pℓ` measures, and completeness
  only needs `v ⊥ L`, which holds for every `c`.
* `ℓ' = 1` means the answer alphabet is `Sym F₂ 1 = Fin 1 → F₂`; a query returns a one-element
  vector rather than a bare bit, since Definition 5.1 has `(F^{ℓ'})`-valued oracles.
* The acceptance condition of the printed verifier is the all-ones system `allOnesCond`, i.e.
  `∑_{t} a_t = 0` on the `p+1` answer bits.
* The corrected verifier `hadBatchedIVData` uses `3p+1` one-bit queries: three BLR probes of
  each input table followed by the original proof probe. It uses the same `(q,c)` coins and hence
  the same `2pℓ` randomness.

## Proof outline

`E` is `F₂`-linear by construction (`hadEncodeₗ`), the Hadamard code has relative distance
exactly `½` (`hadEncodeₗ_hammingDistance`, hence `hadIV_E_dist`), corrected completeness holds on
the nose (`hadBatchedIV_completeness`, which is where `v ⊥ L` is used), augmented soundness holds
with `γ = 1/3` (`hadIV_augmented_soundness`), and the randomness is `2pℓ` (`card_hadRand`).

Soundness is what the paper disposes of as "the now standard analysis": BLR linearity testing
plus Hadamard self-correction. The corrected proof uses the independent per-input BLR equations,
an affine `(q,c)` reindex, and row-space annihilation. The zero-matrix counterexample applies only
to the printed `p+1`-query construction and is recorded as `PCP/GoldreichSudan/ERRATA.md` E36.

## Main definitions

* `hadIdx` — the identification `F₂^ℓ ≃ Fin (2^ℓ)` indexing a Hadamard table.
* `hadEncodeₗ` — the Hadamard encoding as an `F₂`-linear map.
* `allOnesCond` — the parity condition `∑_t a_t = 0`.
* `HadRand`, `hadRow`, `hadQueryFn` — the coins `(q₁,…,q_p; c)`, the row combination `v = cᵀM`,
  and `Verdict`'s `p+1` queries.
* `hadIVData` — the printed `p+1`-query `(E, P, Verdict)` triple.
* `hadBatchedIVData` — the corrected 3p+1-query `(E, P, Verdict)` triple.

## Main results

* `hadEncodeₗ_hammingDistance` — the Hadamard code over `F₂` has minimum distance exactly
  `2^{ℓ-1}`.
* `hadIV_E_dist`, `hadBatchedIV_completeness`, `hadIV_rejProb_eq_parityDefect`, `card_hadRand` —
  Definition 5.1's corrected distance and completeness clauses, the exact rejection expression
  of the printed verifier, and the `2pℓ` randomness count.
* `blr_distanceToAdditive_zmod2`, `blr_soundness_at_hadamard` — the Boolean BLR step: the
  distance of `f` to the linear functions is at most the BLR rejection probability, proved from
  `PCP.ABSSW.BooleanBLR`.
* `hadIV_augmented_soundness` — the corrected augmented-soundness theorem for the batched verifier.
* `lemma55` — the corrected 3p+1-query reading of **Lemma 5.5**.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ## Counting helpers -/

/-- `Probability.eventProb` as a ratio of `Finset` cardinalities, which is how the `½` of the
Hadamard distance bound is transferred to a `hammingDistance`. -/
theorem eventProb_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E = (((Finset.univ.filter E).card : ℝ)) / (Fintype.card Ω : ℝ) := by
  classical
  simp only [Probability.eventProb, Probability.avg]
  congr 1
  rw [← Finset.sum_boole E Finset.univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

/-- Transporting a `Finset.filter` count along an equivalence of index types. -/
theorem card_filter_comp_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (e : α ≃ β) (Q : α → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun b : β => Q (e.symm b)).card = (Finset.univ.filter Q).card := by
  classical
  refine Finset.card_equiv e.symm ?_
  intro b
  simp

/-! ## The Hadamard encoding over `F₂` -/

/-- **The Hadamard table index**: a Hadamard codeword is a table indexed by
`q ∈ F₂^ℓ`, i.e. of length `2^ℓ`. -/
def hadIdx (ℓ : ℕ) : (Fin ℓ → ZMod 2) ≃ Fin (2 ^ ℓ) :=
  Fintype.equivFinOfCardEq (by simp)

/-- **The Hadamard encoding `E`**, as an `F₂`-linear map into
`(F₂^1)^{2^ℓ}`: the `q`-th entry of `E x` is the single bit `⟨q, x⟩`.

Bundling it as a `→ₗ[F₂]` discharges Definition 5.1's requirement that `E` be an `F₂`-linear code
structurally. -/
def hadEncodeₗ (ℓ : ℕ) : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] (Fin (2 ^ ℓ) → Sym (ZMod 2) 1) where
  toFun x := fun j _ => Codes.Hadamard.hadamard x ((hadIdx ℓ).symm j)
  map_add' x y := by
    funext j u
    simp [Codes.Hadamard.hadamard, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext j u
    simp [Codes.Hadamard.hadamard, Finset.mul_sum, mul_left_comm]

@[simp]
theorem hadEncodeₗ_apply (ℓ : ℕ) (x : Fin ℓ → ZMod 2) (j : Fin (2 ^ ℓ)) (u : Fin 1) :
    hadEncodeₗ ℓ x j u = Codes.Hadamard.hadamard x ((hadIdx ℓ).symm j) := rfl

@[simp]
theorem hadEncodeₗ_at_idx (ℓ : ℕ) (x q : Fin ℓ → ZMod 2) (u : Fin 1) :
    hadEncodeₗ ℓ x (hadIdx ℓ q) u = Codes.Hadamard.hadamard x q := by
  rw [hadEncodeₗ_apply, Equiv.symm_apply_apply]

/-- The Hadamard functional `q ↦ ⟨q, z⟩` at a fixed `z`, as an `F₂`-linear map on the query space;
`eventProb_linearMap_ne_zero` is applied to it. -/
def hadFunctional (ℓ : ℕ) (z : Fin ℓ → ZMod 2) : (Fin ℓ → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun q := Codes.Hadamard.hadamard z q
  map_add' q q' := by
    simp [Codes.Hadamard.hadamard, add_mul, Finset.sum_add_distrib]
  map_smul' a q := by
    simp [Codes.Hadamard.hadamard, Finset.mul_sum, mul_assoc]

@[simp]
theorem hadFunctional_apply (ℓ : ℕ) (z q : Fin ℓ → ZMod 2) :
    hadFunctional ℓ z q = Codes.Hadamard.hadamard z q := rfl

/-- A nonzero `z` is detected by some Hadamard query, namely a standard basis vector. -/
theorem exists_hadFunctional_ne_zero {ℓ : ℕ} {z : Fin ℓ → ZMod 2} (hz : z ≠ 0) :
    ∃ q : Fin ℓ → ZMod 2, hadFunctional ℓ z q ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (funext hcon)
  exact ⟨Codes.Hadamard.basisVector i, by
    simpa [Codes.Hadamard.hadamard_basisVector] using hi⟩

/-- **A nonzero linear functional on `F₂^ℓ` vanishes on exactly half the points**: the probability
that a uniform Hadamard query separates `z ≠ 0` from `0` is `½`. This is the relative-distance
statement of the Hadamard code, in probabilistic form. -/
theorem eventProb_hadFunctional_ne_zero {ℓ : ℕ} {z : Fin ℓ → ZMod 2} (hz : z ≠ 0) :
    Probability.eventProb (fun q : Fin ℓ → ZMod 2 => hadFunctional ℓ z q ≠ 0) = 1 / 2 := by
  obtain ⟨q₀, hq₀⟩ := exists_hadFunctional_ne_zero hz
  exact eventProb_linearMap_ne_zero (hadFunctional ℓ z) hq₀

/-- Two Hadamard entries differ exactly where the difference functional is nonzero. -/
theorem hadEncodeₗ_ne_iff {ℓ : ℕ} (x y : Fin ℓ → ZMod 2) (j : Fin (2 ^ ℓ)) :
    hadEncodeₗ ℓ x j ≠ hadEncodeₗ ℓ y j ↔ hadFunctional ℓ (x - y) ((hadIdx ℓ).symm j) ≠ 0 := by
  have hsplit : Codes.Hadamard.hadamard (x - y) ((hadIdx ℓ).symm j)
      = Codes.Hadamard.hadamard x ((hadIdx ℓ).symm j)
        - Codes.Hadamard.hadamard y ((hadIdx ℓ).symm j) := by
    simp [Codes.Hadamard.hadamard, mul_sub, Finset.sum_sub_distrib]
  constructor
  · intro hne hzero
    apply hne
    funext u
    have : Codes.Hadamard.hadamard x ((hadIdx ℓ).symm j)
        = Codes.Hadamard.hadamard y ((hadIdx ℓ).symm j) := by
      have := hzero
      rw [hadFunctional_apply, hsplit, sub_eq_zero] at this
      exact this
    simpa using this
  · intro hne heq
    apply hne
    have : Codes.Hadamard.hadamard x ((hadIdx ℓ).symm j)
        = Codes.Hadamard.hadamard y ((hadIdx ℓ).symm j) := congrFun heq 0
    rw [hadFunctional_apply, hsplit, sub_eq_zero]
    exact this

/-- **The Hadamard code over `F₂` has minimum distance exactly `2^ℓ / 2`**, which is why
`δ = ½` in the statement of Lemma 5.5. -/
theorem hadEncodeₗ_hammingDistance {ℓ : ℕ} {x y : Fin ℓ → ZMod 2} (hxy : x ≠ y) :
    ((PCP.RobustLTC.hammingDistance (hadEncodeₗ ℓ x) (hadEncodeₗ ℓ y) : ℝ))
      = (2 ^ ℓ : ℝ) / 2 := by
  classical
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hcard : Fintype.card (Fin ℓ → ZMod 2) = 2 ^ ℓ := by simp
  have hprob := eventProb_hadFunctional_ne_zero hz
  rw [eventProb_eq_card_div, hcard] at hprob
  have hpos : ((2 : ℝ) ^ ℓ) ≠ 0 := by positivity
  have hcount :
      ((Finset.univ.filter fun q : Fin ℓ → ZMod 2 =>
        hadFunctional ℓ (x - y) q ≠ 0).card : ℝ) = (2 ^ ℓ : ℝ) / 2 := by
    field_simp at hprob
    push_cast at hprob
    linarith [hprob]
  have hfilter :
      PCP.RobustLTC.hammingDistance (hadEncodeₗ ℓ x) (hadEncodeₗ ℓ y)
        = (Finset.univ.filter fun q : Fin ℓ → ZMod 2 =>
            hadFunctional ℓ (x - y) q ≠ 0).card := by
    rw [PCP.RobustLTC.hammingDistance]
    rw [← card_filter_comp_equiv (hadIdx ℓ)
      (fun q : Fin ℓ → ZMod 2 => hadFunctional ℓ (x - y) q ≠ 0)]
    congr 1
    apply Finset.filter_congr
    intro j _
    simpa using hadEncodeₗ_ne_iff x y j
  rw [hfilter]
  exact hcount

/-! ## The parity acceptance condition -/

/-- **The parity condition `a₁ ⊕ ⋯ ⊕ a_{p+1} = 0`**, presented as the
all-ones matrix so that it is literally a `LinearConditions` value, as Definition 5.1 requires.

Over `F₂` this is exactly `(X₁)_{q₁} ⊕ ⋯ ⊕ (X_p)_{q_p} = (X_{p+1})_{(q₁,…,q_p) ⊕ v}`, since
negation is trivial in characteristic `2`. -/
def allOnesCond (F : Type*) [Field F] (m : ℕ) : LinearConditions F m := ⟨fun _ _ => 1⟩

theorem allOnesCond_sat_iff {F : Type*} [Field F] {m : ℕ} (x : Fin m → F) :
    (allOnesCond F m).Sat x ↔ ∑ i, x i = 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hx := congrFun h ⟨0, hm⟩
      simpa [allOnesCond, LinearConditions.Sat, Matrix.mulVec, dotProduct] using hx
  · intro h
    funext r
    simpa [allOnesCond, LinearConditions.Sat, Matrix.mulVec, dotProduct] using h

/-! ## Summing a `p'`-query view when `ℓ' = 1` -/

/-- With answer length `ℓ' = 1`, the `p' · 1` field elements read by `Verdict` are just the `p'`
answers, so their sum is the sum of the queried bits. -/
theorem sum_view_ell_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p ℓ p' : ℕ}
    (V : LinearInnerVerifierData F p ℓ p' 1) (L : LinearConditions F (p * ℓ))
    (X : OracleIdx p V.n V.N → Sym F 1) (R : V.Rand) :
    ∑ i : Fin (p' * 1), V.view L X R i = ∑ t : Fin p', X (V.query L R t) 0 := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := p') (n := 1)) (V.view L X R)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro t _
  simp [LinearInnerVerifierData.view]

/-! ## The coins, the row combination, and the query pattern -/

/-- **The coins of Lemma 5.5**: `q₁, …, q_p ∈ F₂^ℓ` together with the
coefficient vector `c ∈ F₂^{pℓ}` of the random linear combination of the rows of `M`.

Its cardinality is `2^{2pℓ}`, i.e. `2pℓ` random bits, matching Lemma 5.5; see `card_hadRand`. -/
abbrev HadRand (p ℓ : ℕ) : Type := (Fin p → Fin ℓ → ZMod 2) × (Fin (p * ℓ) → ZMod 2)

/-- **The `2pℓ` random bits of Lemma 5.5.** -/
theorem card_hadRand (p ℓ : ℕ) : Fintype.card (HadRand p ℓ) = 2 ^ (2 * (p * ℓ)) := by
  have h1 : Fintype.card (Fin p → Fin ℓ → ZMod 2) = 2 ^ (p * ℓ) := by
    simp [pow_mul']
  have h2 : Fintype.card (Fin (p * ℓ) → ZMod 2) = 2 ^ (p * ℓ) := by simp
  rw [Fintype.card_prod, h1, h2, ← pow_add, two_mul]

/-- **`v = cᵀM`, a linear combination of the rows of `M`**: the vector the
verifier adds to `(q₁,…,q_p)` before probing the proof oracle. -/
def hadRow {p ℓ : ℕ} (L : LinearConditions (ZMod 2) (p * ℓ)) (c : Fin (p * ℓ) → ZMod 2) :
    Fin (p * ℓ) → ZMod 2 :=
  Matrix.vecMul c L.matrix

/-- **`v` is orthogonal to `L`** ("a random vector `v` orthogonal to the
subspace `L`"): for every coefficient vector `c` and every `y` satisfying `L`, `⟨v, y⟩ = 0`.

This is the one place completeness uses anything about `M`. -/
theorem hadRow_dot_eq_zero {p ℓ : ℕ} (L : LinearConditions (ZMod 2) (p * ℓ))
    (c : Fin (p * ℓ) → ZMod 2) {y : Fin (p * ℓ) → ZMod 2} (hy : L.Sat y) :
    Codes.Hadamard.hadamard y (hadRow L c) = 0 := by
  have h : hadRow L c ⬝ᵥ y = c ⬝ᵥ L.matrix.mulVec y := (Matrix.dotProduct_mulVec c L.matrix y).symm
  rw [LinearConditions.Sat] at hy
  rw [hy] at h
  simpa [Codes.Hadamard.hadamard, dotProduct, hadRow] using h

/-- **`Verdict`'s `p+1` queries**: entry `q_i` of `X_i` for `i ≤ p`, and entry
`(q₁,…,q_p) ⊕ v` of the proof oracle `X_{p+1}`. -/
def hadQueryFn (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ)) (R : HadRand p ℓ) :
    Fin (p + 1) → OracleIdx p (2 ^ ℓ) (2 ^ (p * ℓ)) :=
  Fin.snoc (α := fun _ => OracleIdx p (2 ^ ℓ) (2 ^ (p * ℓ)))
    (fun i : Fin p => Sum.inl (i, hadIdx ℓ (R.1 i)))
    (Sum.inr (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2)))

/-! ## The verifier of Lemma 5.5 -/

/-- **The `(E, P, Verdict)` triple of Lemma 5.5**.

`E` is the Hadamard encoding of `x ∈ F₂^ℓ` (length `2^ℓ`); `P(L, x₁,…,x_p)` is the Hadamard
encoding of `(x₁,…,x_p) ∈ F₂^{pℓ}` (length `2^{pℓ}`), and does not depend on `L`; `Verdict` reads
`p+1` bits and checks their parity. -/
def hadIVData (p ℓ : ℕ) : LinearInnerVerifierData (ZMod 2) p ℓ (p + 1) 1 where
  n := 2 ^ ℓ
  N := 2 ^ (p * ℓ)
  Rand := HadRand p ℓ
  E := hadEncodeₗ ℓ
  P := fun _L x => hadEncodeₗ (p * ℓ) (flatten x)
  query := hadQueryFn p ℓ
  cond := fun _L _R => allOnesCond (ZMod 2) ((p + 1) * 1)

@[simp] theorem hadIVData_n (p ℓ : ℕ) : (hadIVData p ℓ).n = 2 ^ ℓ := rfl
@[simp] theorem hadIVData_N (p ℓ : ℕ) : (hadIVData p ℓ).N = 2 ^ (p * ℓ) := rfl

/-! ## The corrected batched verifier -/

/- The p+1-query data above is the literal construction printed in the paper, and carries the
completeness and parity identities for it.  The following data is the corrected verifier used for
the soundness theorem. -/

/-- The three BLR slots belonging to input `i`. -/
def hadBatchedSlot (p : ℕ) (i : Fin p) (k : Fin 3) : Fin (3 * p + 1) :=
  Fin.castSucc (finProdFinEquiv (k, i))

/-- The `i`th length-`ℓ` block of the flattened coefficient vector. -/
def hadBatchedCBlock (p ℓ : ℕ) (c : Fin (p * ℓ) → ZMod 2) (i : Fin p) : Fin ℓ → ZMod 2 :=
  fun j => c (finProdFinEquiv (i, j))

/-- The three input probes: `q_i`, `c_i`, and `q_i+c_i`. -/
def hadBatchedInputQuery (p ℓ : ℕ) (R : HadRand p ℓ) (i : Fin p) (k : Fin 3) :
    OracleIdx p (2 ^ ℓ) (2 ^ (p * ℓ)) :=
  if k = 0 then
    Sum.inl (i, hadIdx ℓ (R.1 i))
  else if k = 1 then
    Sum.inl (i, hadIdx ℓ (hadBatchedCBlock p ℓ R.2 i))
  else
    Sum.inl (i, hadIdx ℓ (R.1 i + hadBatchedCBlock p ℓ R.2 i))

/-- The corrected query pattern: three probes per input and the original proof probe. -/
def hadBatchedQueryFn (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ)) (R : HadRand p ℓ) :
    Fin (3 * p + 1) → OracleIdx p (2 ^ ℓ) (2 ^ (p * ℓ)) :=
  Fin.snoc (α := fun _ => OracleIdx p (2 ^ ℓ) (2 ^ (p * ℓ)))
    (fun s : Fin (3 * p) =>
      let ki := (finProdFinEquiv (m := 3) (n := p)).symm s
      hadBatchedInputQuery p ℓ R ki.2 ki.1)
    (Sum.inr (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2)))

@[simp]
theorem hadBatchedQueryFn_slot (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ))
    (R : HadRand p ℓ) (i : Fin p) (k : Fin 3) :
    hadBatchedQueryFn p ℓ L R (hadBatchedSlot p i k) =
      hadBatchedInputQuery p ℓ R i k := by
  unfold hadBatchedQueryFn hadBatchedSlot
  rw [Fin.snoc_castSucc]
  change hadBatchedInputQuery p ℓ R
      ((finProdFinEquiv (m := 3) (n := p)).symm
        (finProdFinEquiv (k, i))).2
      ((finProdFinEquiv (m := 3) (n := p)).symm
        (finProdFinEquiv (k, i))).1 = _
  rw [Equiv.symm_apply_apply]

@[simp]
theorem hadBatchedQueryFn_last (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ))
    (R : HadRand p ℓ) :
    hadBatchedQueryFn p ℓ L R (Fin.last (3 * p)) =
      Sum.inr (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2)) := by
  simp [hadBatchedQueryFn]

/-- The BLR row in the scalar `3p+1` condition matrix. -/
def hadBatchedTripleCoeff (p : ℕ) (i : Fin p) (s : Fin (3 * p + 1)) : ZMod 2 :=
  (if s = hadBatchedSlot p i 0 then 1 else 0) +
    (if s = hadBatchedSlot p i 1 then 1 else 0) +
      (if s = hadBatchedSlot p i 2 then 1 else 0)

/-- The scalar joint-consistency row, selecting the first BLR slot of every input and the proof.
The other rows of the square condition matrix repeat this row. -/
def hadBatchedConsistencyCoeff (p : ℕ) (s : Fin (3 * p + 1)) : ZMod 2 :=
  (∑ i : Fin p, if s = hadBatchedSlot p i 0 then 1 else 0) +
    (if s = Fin.last (3 * p) then 1 else 0)

/-- The square scalar matrix whose first p rows are BLR tests and whose remaining rows are the
joint consistency test. -/
def hadBatchedCondMatrix (p : ℕ) : Matrix (Fin (3 * p + 1)) (Fin (3 * p + 1)) (ZMod 2) :=
  fun r s =>
    if hr : r.val < p then
      hadBatchedTripleCoeff p ⟨r.val, hr⟩ s
    else
      hadBatchedConsistencyCoeff p s

/-- `hadBatchedCondMatrix` reindexed by `Fin ((3p+1)·1)`, the index type of the view when every
answer is a one-element vector (`ℓ' = 1`). -/
def hadBatchedFullCondMatrix (p : ℕ) :
    Matrix (Fin ((3 * p + 1) * 1)) (Fin ((3 * p + 1) * 1)) (ZMod 2) :=
  fun r s =>
    hadBatchedCondMatrix p
      ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm r).1
      ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm s).1

/-- The scalar condition associated with `hadBatchedCondMatrix`. -/
def hadBatchedCond (p : ℕ) : LinearConditions (ZMod 2) (3 * p + 1) :=
  ⟨hadBatchedCondMatrix p⟩

/-- The scalar view of a `(3p+1)·1` response vector. -/
def hadBatchedScalarView (p : ℕ) (z : Fin ((3 * p + 1) * 1) → ZMod 2) :
    Fin (3 * p + 1) → ZMod 2 :=
  fun t => z (finProdFinEquiv (t, 0))

/-- The corrected `(E, P, Verdict)` triple of Lemma 5.5: the same Hadamard encoding, proof and
coins as `hadIVData`, with the `3p + 1` queries of `hadBatchedQueryFn` checked against the
condition matrix `hadBatchedFullCondMatrix` (one BLR equation per input table and the parity
equation of the printed verifier). -/
def hadBatchedIVData (p ℓ : ℕ) :
    LinearInnerVerifierData (ZMod 2) p ℓ (3 * p + 1) 1 where
  n := 2 ^ ℓ
  N := 2 ^ (p * ℓ)
  Rand := HadRand p ℓ
  E := hadEncodeₗ ℓ
  P := fun _L x => hadEncodeₗ (p * ℓ) (flatten x)
  query := hadBatchedQueryFn p ℓ
  cond := fun _L _R => ⟨hadBatchedFullCondMatrix p⟩

@[simp] theorem hadBatchedIVData_n (p ℓ : ℕ) : (hadBatchedIVData p ℓ).n = 2 ^ ℓ := rfl
@[simp] theorem hadBatchedIVData_N (p ℓ : ℕ) : (hadBatchedIVData p ℓ).N = 2 ^ (p * ℓ) := rfl

theorem hadBatchedTripleCoeff_sum (p : ℕ) (i : Fin p)
    (z : Fin (3 * p + 1) → ZMod 2) :
    ∑ s, hadBatchedTripleCoeff p i s * z s =
      z (hadBatchedSlot p i 0) + z (hadBatchedSlot p i 1) + z (hadBatchedSlot p i 2) := by
  simp only [hadBatchedTripleCoeff, add_mul, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

theorem hadBatchedConsistencyCoeff_sum (p : ℕ) (z : Fin (3 * p + 1) → ZMod 2) :
    ∑ s, hadBatchedConsistencyCoeff p s * z s =
      (∑ i : Fin p, z (hadBatchedSlot p i 0)) + z (Fin.last (3 * p)) := by
  simp only [hadBatchedConsistencyCoeff, add_mul, Finset.sum_add_distrib]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

theorem hadBatchedCondMatrix_mulVec (p : ℕ) (z : Fin (3 * p + 1) → ZMod 2)
    (r : Fin (3 * p + 1)) :
    (hadBatchedCondMatrix p).mulVec z r =
      if hr : r.val < p then
        let i : Fin p := ⟨r.val, hr⟩
        z (hadBatchedSlot p i 0) + z (hadBatchedSlot p i 1) + z (hadBatchedSlot p i 2)
      else
        (∑ i : Fin p, z (hadBatchedSlot p i 0)) + z (Fin.last (3 * p)) := by
  unfold Matrix.mulVec dotProduct
  by_cases hr : r.val < p
  · simp only [hadBatchedCondMatrix, dite_eq_left hr]
    rw [hadBatchedTripleCoeff_sum]
  · simp only [hadBatchedCondMatrix, dite_eq_right hr]
    rw [hadBatchedConsistencyCoeff_sum]

theorem hadBatchedCond_sat_iff (p : ℕ) (z : Fin (3 * p + 1) → ZMod 2) :
    (hadBatchedCond p).Sat z ↔
      (∀ i : Fin p,
        z (hadBatchedSlot p i 0) + z (hadBatchedSlot p i 1) +
            z (hadBatchedSlot p i 2) = 0) ∧
        (∑ i : Fin p, z (hadBatchedSlot p i 0)) + z (Fin.last (3 * p)) = 0 := by
  constructor
  · intro h
    constructor
    · intro i
      have hi := congrFun h ⟨i.val, by omega⟩
      change (hadBatchedCondMatrix p).mulVec z ⟨i.val, by omega⟩ = 0 at hi
      rw [hadBatchedCondMatrix_mulVec] at hi
      simpa [i.isLt] using hi
    · have hlast := congrFun h (Fin.last (3 * p))
      have hnot : ¬ (3 * p : ℕ) < p := by omega
      change (hadBatchedCondMatrix p).mulVec z (Fin.last (3 * p)) = 0 at hlast
      rw [hadBatchedCondMatrix_mulVec] at hlast
      have hnot' : ¬ (Fin.last (3 * p)).val < p := by
        simpa using hnot
      split at hlast
      · rename_i hbad
        exact False.elim (hnot' hbad)
      · exact hlast
  · rintro ⟨hblr, hcons⟩
    change (hadBatchedCondMatrix p).mulVec z = 0
    funext r
    rw [hadBatchedCondMatrix_mulVec]
    by_cases hr : r.val < p
    · simpa [hr] using hblr ⟨r.val, hr⟩
    · simpa [hr] using hcons

theorem hadBatchedCondMatrix_mulVec_full (p : ℕ) (z : Fin ((3 * p + 1) * 1) → ZMod 2)
    (r : Fin ((3 * p + 1) * 1)) :
    (hadBatchedFullCondMatrix p).mulVec z r =
      (hadBatchedCondMatrix p).mulVec (hadBatchedScalarView p z)
        ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm r).1 := by
  unfold hadBatchedFullCondMatrix hadBatchedScalarView Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3 * p + 1) (n := 1))
    (fun s : Fin ((3 * p + 1) * 1) =>
      hadBatchedCondMatrix p
        ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm r).1
        ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm s).1 * z s)]
  rw [Fintype.sum_prod_type]
  simp

theorem hadBatchedCond_sat_iff_full (p : ℕ)
    (z : Fin ((3 * p + 1) * 1) → ZMod 2) :
    (⟨fun r s =>
      hadBatchedCondMatrix p
        ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm r).1
        ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm s).1⟩ :
      LinearConditions (ZMod 2) ((3 * p + 1) * 1)).Sat z ↔
      (∀ i : Fin p,
        hadBatchedScalarView p z (hadBatchedSlot p i 0) +
            hadBatchedScalarView p z (hadBatchedSlot p i 1) +
            hadBatchedScalarView p z (hadBatchedSlot p i 2) = 0) ∧
        (∑ i : Fin p, hadBatchedScalarView p z (hadBatchedSlot p i 0)) +
            hadBatchedScalarView p z (Fin.last (3 * p)) = 0 := by
  change (hadBatchedFullCondMatrix p).mulVec z = 0 ↔ _
  constructor
  · intro h
    have hs : (hadBatchedCond p).Sat (hadBatchedScalarView p z) := by
      change (hadBatchedCondMatrix p).mulVec (hadBatchedScalarView p z) = 0
      funext r
      have hr := congrFun h (finProdFinEquiv (m := 3 * p + 1) (n := 1) (r, 0))
      rw [hadBatchedCondMatrix_mulVec_full] at hr
      simpa using hr
    exact (hadBatchedCond_sat_iff p (hadBatchedScalarView p z)).mp hs
  · intro h
    have hs : (hadBatchedCond p).Sat (hadBatchedScalarView p z) :=
      (hadBatchedCond_sat_iff p (hadBatchedScalarView p z)).mpr h
    change (hadBatchedFullCondMatrix p).mulVec z = 0
    funext r
    rw [hadBatchedCondMatrix_mulVec_full]
    have hr := congrFun hs
      ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm r).1
    simpa [hadBatchedCond] using hr

/-- The simultaneous per-input event under `HadRand` factors through the independent pairs
`(q_i,c_i)`.  This is the product identity needed to compare all BLR corrections at once, without
losing a factor of `p` in the soundness constant. -/
theorem eventProb_hadRand_exists_pair
    {p ℓ : ℕ}
    (A : Fin p → (Fin ℓ → ZMod 2) → (Fin ℓ → ZMod 2) → Prop) :
    Probability.eventProb (fun R : HadRand p ℓ =>
      ∃ i, A i (R.1 i) (fun j => R.2 (finProdFinEquiv (i, j)))) =
      1 - ∏ i, (1 - Probability.eventProb
        (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2)) := by
  classical
  let eFlat : (Fin p → Fin ℓ → ZMod 2) ≃ (Fin (p * ℓ) → ZMod 2) :=
    { toFun := flatten
      invFun := fun y i j => y (finProdFinEquiv (i, j))
      left_inv := by
        intro q
        funext i j
        change q ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
            ((finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = q i j
        rw [finProdFinEquiv.symm_apply_apply]
      right_inv := by
        intro y
        funext k
        let ij := finProdFinEquiv.symm k
        change y (finProdFinEquiv (ij.1, ij.2)) = y k
        rw [finProdFinEquiv.apply_symm_apply] }
  let ePair :
      HadRand p ℓ ≃
        (Fin p → ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2))) :=
    { toFun := fun R i => (R.1 i, fun j => R.2 (finProdFinEquiv (i, j)))
      invFun := fun S => (fun i => (S i).1, eFlat (fun i => (S i).2))
      left_inv := by
        rintro ⟨q, c⟩
        apply Prod.ext
        · funext i
          rfl
        · funext k
          let ij := finProdFinEquiv.symm k
          change c (finProdFinEquiv (ij.1, ij.2)) = c k
          rw [finProdFinEquiv.apply_symm_apply]
      right_inv := by
        intro S
        funext i
        apply Prod.ext
        · rfl
        · funext j
          simp only [eFlat]
          change flatten (fun i => (S i).2) (finProdFinEquiv (i, j)) = (S i).2 j
          unfold flatten
          rw [finProdFinEquiv.symm_apply_apply] }
  have hpi :
      ∀ P : Fin p → ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) → Prop,
        Probability.eventProb (fun M : Fin p →
            ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
          ∀ i, P i (M i)) =
          ∏ i, Probability.eventProb (fun z :
              (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => P i z) := by
    intro P
    rw [eventProb_eq_card_div]
    have hfilter :
        (Finset.univ.filter (fun M : Fin p →
            ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
          ∀ i, P i (M i))) =
          Fintype.piFinset
            (fun i : Fin p => Finset.univ.filter
              (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => P i z)) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    rw [hfilter, Fintype.card_piFinset]
    rw [Finset.prod_congr rfl
      (fun i _ => eventProb_eq_card_div
        (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => P i z))]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hunion :
      Probability.eventProb (fun M : Fin p →
          ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
        ∃ i, A i (M i).1 (M i).2) =
        1 - ∏ i, (1 - Probability.eventProb
          (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2)) := by
    have hnot :
        Probability.eventProb (fun M : Fin p →
            ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
          ¬ ∃ i, A i (M i).1 (M i).2) =
          1 - Probability.eventProb (fun M : Fin p →
            ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
          ∃ i, A i (M i).1 (M i).2) :=
      Probability.eventProb_not_eq_one_sub _
    have hprod :
        Probability.eventProb (fun M : Fin p →
            ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
          ∀ i, ¬ A i (M i).1 (M i).2) =
          ∏ i, (1 - Probability.eventProb
            (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2)) := by
      calc
        Probability.eventProb (fun M : Fin p →
            ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
          ∀ i, ¬ A i (M i).1 (M i).2) =
            ∏ i, Probability.eventProb
              (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) =>
                ¬ A i z.1 z.2) :=
          hpi (fun (i : Fin p) (z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
            ¬ A i z.1 z.2)
        _ = ∏ i, (1 - Probability.eventProb
            (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2) : ℝ) := by
          apply Finset.prod_congr rfl
          intro i _
          exact Probability.eventProb_not_eq_one_sub
            (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2)
    have heq :
        Probability.eventProb (fun M : Fin p →
            ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
          ¬ ∃ i, A i (M i).1 (M i).2) =
          Probability.eventProb (fun M : Fin p →
            ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
          ∀ i, ¬ A i (M i).1 (M i).2) := by
      apply Probability.eventProb_equiv (Equiv.refl _)
      intro M
      simp
    rw [heq, hprod] at hnot
    linarith
  have hpair :
      Probability.eventProb (fun R : HadRand p ℓ =>
        ∃ i, A i (R.1 i) (fun j => R.2 (finProdFinEquiv (i, j)))) =
        Probability.eventProb (fun M : Fin p →
          ((Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2)) =>
        ∃ i, A i (M i).1 (M i).2) := by
    exact Probability.eventProb_equiv ePair _ _ (by
      intro R
      rfl)
  rw [hpair, hunion]

/-- When the simultaneous failure probability is at most one half, independence converts it into
a constant-factor bound on the sum of the individual failure probabilities.  This is the aggregate
BLR estimate used by the corrected soundness proof. -/
theorem sum_eventProb_le_two_mul_eventProb_hadRand_exists_pair
    {p ℓ : ℕ}
    (A : Fin p → (Fin ℓ → ZMod 2) → (Fin ℓ → ZMod 2) → Prop)
    (hhalf : Probability.eventProb (fun R : HadRand p ℓ =>
      ∃ i, A i (R.1 i) (fun j => R.2 (finProdFinEquiv (i, j)))) ≤ (1 / 2 : ℝ)) :
    ∑ i, Probability.eventProb
        (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2) ≤
      2 * Probability.eventProb (fun R : HadRand p ℓ =>
        ∃ i, A i (R.1 i) (fun j => R.2 (finProdFinEquiv (i, j)))) := by
  classical
  let a : Fin p → ℝ := fun i =>
    Probability.eventProb
      (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2)
  let ρ : ℝ := Probability.eventProb (fun R : HadRand p ℓ =>
    ∃ i, A i (R.1 i) (fun j => R.2 (finProdFinEquiv (i, j))))
  have ha0 (i : Fin p) : 0 ≤ a i := by
    exact Probability.eventProb_nonneg _
  have ha1 (i : Fin p) : a i ≤ 1 := by
    exact Probability.eventProb_le_one _
  have hprod_aux : ∀ s : Finset (Fin p),
      (1 + ∑ i ∈ s, a i) * ∏ i ∈ s, (1 - a i) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        norm_num
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi]
        have hprod_nonneg : 0 ≤ ∏ j ∈ s, (1 - a j) :=
          Finset.prod_nonneg fun j _ => sub_nonneg.mpr (ha1 j)
        have hsum_nonneg : 0 ≤ ∑ j ∈ s, a j :=
          Finset.sum_nonneg fun j _ => ha0 j
        have hfactor :
            (1 + (∑ j ∈ s, a j) + a i) * (1 - a i) ≤
              1 + ∑ j ∈ s, a j := by
          nlinarith [ha0 i]
        calc
          (1 + (a i + ∑ j ∈ s, a j)) *
                ((1 - a i) * ∏ j ∈ s, (1 - a j)) =
              ((1 + (∑ j ∈ s, a j) + a i) * (1 - a i)) *
                ∏ j ∈ s, (1 - a j) := by ring
          _ ≤ (1 + ∑ j ∈ s, a j) * ∏ j ∈ s, (1 - a j) :=
            mul_le_mul_of_nonneg_right hfactor hprod_nonneg
          _ ≤ 1 := ih
  have hprod :
      (1 + ∑ i, a i) * ∏ i, (1 - a i) ≤ 1 := by
    simpa using hprod_aux Finset.univ
  have hρeq : ρ = 1 - ∏ i, (1 - a i) := by
    simpa [ρ, a] using eventProb_hadRand_exists_pair A
  have hρhalf : ρ ≤ (1 / 2 : ℝ) := by
    simpa [ρ] using hhalf
  have hsum_nonneg : 0 ≤ ∑ i, a i :=
    Finset.sum_nonneg fun i _ => ha0 i
  have hprod_eq : (∏ i, (1 - a i)) = 1 - ρ := by
    linarith
  rw [hprod_eq] at hprod
  have hgap : 0 ≤ (∑ i, a i) * ((1 / 2 : ℝ) - ρ) :=
    mul_nonneg hsum_nonneg (sub_nonneg.mpr hρhalf)
  have hmain : (∑ i, a i) ≤ 2 * ρ := by
    nlinarith
  simpa [a, ρ] using hmain

/-! ### Distance -/

/-- **Definition 5.1's distance clause for the Hadamard code**: `E` has minimum distance at
least `½ · 2^ℓ`. Equality in fact holds (`hadEncodeₗ_hammingDistance`). -/
theorem hadIV_E_dist (p ℓ : ℕ) : ∀ x y : Fin ℓ → ZMod 2, x ≠ y →
    (1 / 2 : ℝ) * (((hadBatchedIVData p ℓ).n : ℕ) : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        ((hadBatchedIVData p ℓ).E x) ((hadBatchedIVData p ℓ).E y) : ℝ) := by
  intro x y hxy
  have h := hadEncodeₗ_hammingDistance (ℓ := ℓ) hxy
  have hn : (((hadBatchedIVData p ℓ).n : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by
    simp
  rw [hn]
  show (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ ≤
    (PCP.RobustLTC.hammingDistance (hadEncodeₗ ℓ x) (hadEncodeₗ ℓ y) : ℝ)
  rw [h]
  linarith

/-! ### Completeness -/

/-- The Hadamard inner product of two flattened `p`-tuples splits blockwise: this is why the
verifier's parity check telescopes. -/
theorem hadamard_flatten {p ℓ : ℕ} (x q : Fin p → Sym (ZMod 2) ℓ) :
    Codes.Hadamard.hadamard (flatten x) (flatten q)
      = ∑ i : Fin p, Codes.Hadamard.hadamard (x i) (q i) := by
  rw [Codes.Hadamard.hadamard]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := p) (n := ℓ))
    (fun k => flatten q k * flatten x k)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [Codes.Hadamard.hadamard, flatten]

/-- The Hadamard inner product is additive in the query. -/
theorem hadamard_add_query {m : ℕ} (y u v : Fin m → ZMod 2) :
    Codes.Hadamard.hadamard y (u + v)
      = Codes.Hadamard.hadamard y u + Codes.Hadamard.hadamard y v := by
  simp [Codes.Hadamard.hadamard, add_mul, Finset.sum_add_distrib]

/-- The affine shear behind the corrected consistency analysis. Replacing the uniform tuple `q` by
`z = flatten q + hadRow L c` preserves the joint uniform distribution with `c`, and exposes the
row-space term as a separate Hadamard inner product. -/
theorem eventProb_hadConsistency_eq_affineShear
    {p ℓ : ℕ} (L : LinearConditions (ZMod 2) (p * ℓ))
    (x : Fin p → Sym (ZMod 2) ℓ)
    (h : (Fin (p * ℓ) → ZMod 2) → ZMod 2) :
    Probability.eventProb (fun R : HadRand p ℓ =>
      (∑ i : Fin p, Codes.Hadamard.hadamard (x i) (R.1 i)) +
          h (flatten R.1 + hadRow L R.2) ≠ 0) =
      Probability.eventProb (fun zc :
          (Fin (p * ℓ) → ZMod 2) × (Fin (p * ℓ) → ZMod 2) =>
        h zc.1 + Codes.Hadamard.hadamard (flatten x) zc.1 +
            Codes.Hadamard.hadamard (flatten x) (hadRow L zc.2) ≠ 0) := by
  classical
  let e : HadRand p ℓ ≃
      ((Fin (p * ℓ) → ZMod 2) × (Fin (p * ℓ) → ZMod 2)) :=
    { toFun := fun R => (flatten R.1 + hadRow L R.2, R.2)
      invFun := fun zc =>
        (fun i j => (zc.1 + hadRow L zc.2) (finProdFinEquiv (i, j)), zc.2)
      left_inv := by
        rintro ⟨q, c⟩
        apply Prod.ext
        · funext i j
          change ((flatten q + hadRow L c) + hadRow L c)
              (finProdFinEquiv (i, j)) = q i j
          simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          change q (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
              (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = q i j
          rw [finProdFinEquiv.symm_apply_apply]
        · rfl
      right_inv := by
        rintro ⟨z, c⟩
        apply Prod.ext
        · funext k
          let ij := finProdFinEquiv.symm k
          change (z + hadRow L c) (finProdFinEquiv (ij.1, ij.2)) +
              hadRow L c k = z k
          rw [finProdFinEquiv.apply_symm_apply]
          simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rfl }
  apply Probability.eventProb_equiv e
  intro R
  change ((∑ i : Fin p, Codes.Hadamard.hadamard (x i) (R.1 i)) +
        h (flatten R.1 + hadRow L R.2) ≠ 0) ↔
      h (flatten R.1 + hadRow L R.2) +
          Codes.Hadamard.hadamard (flatten x) (flatten R.1 + hadRow L R.2) +
            Codes.Hadamard.hadamard (flatten x) (hadRow L R.2) ≠ 0
  rw [← hadamard_flatten x R.1, hadamard_add_query]
  have hcancel :
      h (flatten R.1 + hadRow L R.2) +
            (Codes.Hadamard.hadamard (flatten x) (flatten R.1) +
              Codes.Hadamard.hadamard (flatten x) (hadRow L R.2)) +
          Codes.Hadamard.hadamard (flatten x) (hadRow L R.2) =
        Codes.Hadamard.hadamard (flatten x) (flatten R.1) +
          h (flatten R.1 + hadRow L R.2) := by
    calc
      _ = h (flatten R.1 + hadRow L R.2) +
            Codes.Hadamard.hadamard (flatten x) (flatten R.1) +
              (Codes.Hadamard.hadamard (flatten x) (hadRow L R.2) +
                Codes.Hadamard.hadamard (flatten x) (hadRow L R.2)) := by
        abel
      _ = h (flatten R.1 + hadRow L R.2) +
            Codes.Hadamard.hadamard (flatten x) (flatten R.1) := by
        rw [CharTwo.add_self_eq_zero, add_zero]
      _ = _ := add_comm _ _
  rw [hcancel]

/-- If the decoded tuple violates `L`, the row-space term in the sheared consistency test is a
nonzero `F₂`-functional of `c`. Hence for each fixed `z` the test rejects with probability exactly
one half over `c`, and so does the full joint test. -/
theorem eventProb_hadConsistency_eq_half_of_not_sat
    {p ℓ : ℕ} (L : LinearConditions (ZMod 2) (p * ℓ))
    (x : Fin p → Sym (ZMod 2) ℓ)
    (h : (Fin (p * ℓ) → ZMod 2) → ZMod 2)
    (hnot : ¬ L.Sat (flatten x)) :
    Probability.eventProb (fun R : HadRand p ℓ =>
      (∑ i : Fin p, Codes.Hadamard.hadamard (x i) (R.1 i)) +
          h (flatten R.1 + hadRow L R.2) ≠ 0) = 1 / 2 := by
  classical
  have hw : L.matrix.mulVec (flatten x) ≠ 0 := by
    simpa [LinearConditions.Sat] using hnot
  have hrow (c : Fin (p * ℓ) → ZMod 2) :
      Codes.Hadamard.hadamard (flatten x) (hadRow L c) =
        hadFunctional (p * ℓ) (L.matrix.mulVec (flatten x)) c := by
    have hdot :
        hadRow L c ⬝ᵥ flatten x =
          c ⬝ᵥ L.matrix.mulVec (flatten x) :=
      (Matrix.dotProduct_mulVec c L.matrix (flatten x)).symm
    simpa [Codes.Hadamard.hadamard, hadFunctional, dotProduct] using hdot
  have hbase :
      Probability.eventProb (fun c : Fin (p * ℓ) → ZMod 2 =>
        hadFunctional (p * ℓ) (L.matrix.mulVec (flatten x)) c ≠ 0) = 1 / 2 :=
    eventProb_hadFunctional_ne_zero hw
  have hfiber (z : Fin (p * ℓ) → ZMod 2) :
      Probability.eventProb (fun c : Fin (p * ℓ) → ZMod 2 =>
        h z + Codes.Hadamard.hadamard (flatten x) z +
            Codes.Hadamard.hadamard (flatten x) (hadRow L c) ≠ 0) = 1 / 2 := by
    simp_rw [hrow]
    generalize h z + Codes.Hadamard.hadamard (flatten x) z = b
    by_cases hb : b = 0
    · rw [hb]
      simpa only [zero_add] using hbase
    · have hb1 : b = 1 := by
        have hbit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        exact hbit b hb
      rw [hb1]
      have hcomp := Probability.eventProb_not_eq_one_sub
        (fun c : Fin (p * ℓ) → ZMod 2 =>
          hadFunctional (p * ℓ) (L.matrix.mulVec (flatten x)) c ≠ 0)
      have hevent :
          (fun c : Fin (p * ℓ) → ZMod 2 =>
            (1 : ZMod 2) +
                hadFunctional (p * ℓ) (L.matrix.mulVec (flatten x)) c ≠ 0) =
          (fun c : Fin (p * ℓ) → ZMod 2 =>
            ¬ hadFunctional (p * ℓ) (L.matrix.mulVec (flatten x)) c ≠ 0) := by
        funext c
        apply propext
        constructor
        · intro hsum hne
          apply hsum
          have hbit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
          rw [hbit _ hne, CharTwo.add_self_eq_zero]
        · intro hzero
          have ha0 :
              hadFunctional (p * ℓ) (L.matrix.mulVec (flatten x)) c = 0 := by
            simpa using hzero
          simp [ha0]
      rw [hevent, hcomp, hbase]
      norm_num
  rw [eventProb_hadConsistency_eq_affineShear L x h]
  rw [Probability.eventProb_prod_eq_avg_right]
  simp_rw [hfiber]
  exact Probability.avg_const _

/-- If the decoded tuple satisfies `L`, the row-space term vanishes and the corrected consistency
test rejects with probability exactly the relative distance of the proof table from the honest
Hadamard proof. -/
theorem eventProb_hadConsistency_eq_proofDistance_of_sat
    {p ℓ : ℕ} (L : LinearConditions (ZMod 2) (p * ℓ))
    (x : Fin p → Sym (ZMod 2) ℓ)
    (H : Fin (2 ^ (p * ℓ)) → Sym (ZMod 2) 1)
    (hsat : L.Sat (flatten x)) :
    Probability.eventProb (fun R : HadRand p ℓ =>
      (∑ i : Fin p, Codes.Hadamard.hadamard (x i) (R.1 i)) +
          H (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2)) 0 ≠ 0) =
      PCP.RobustLTC.relativeDistance H (hadEncodeₗ (p * ℓ) (flatten x)) := by
  rw [eventProb_hadConsistency_eq_affineShear L x
    (fun z => H (hadIdx (p * ℓ) z) 0)]
  have hproduct :
      Probability.eventProb (fun zc :
          (Fin (p * ℓ) → ZMod 2) × (Fin (p * ℓ) → ZMod 2) =>
        H (hadIdx (p * ℓ) zc.1) 0 +
            Codes.Hadamard.hadamard (flatten x) zc.1 +
              Codes.Hadamard.hadamard (flatten x) (hadRow L zc.2) ≠ 0) =
        Probability.eventProb (fun z : Fin (p * ℓ) → ZMod 2 =>
          H (hadIdx (p * ℓ) z) 0 +
              Codes.Hadamard.hadamard (flatten x) z ≠ 0) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    simp_rw [hadRow_dot_eq_zero L _ hsat, add_zero]
    simp_rw [Probability.eventProb_const]
    rfl
  rw [hproduct]
  have hpoint (z : Fin (p * ℓ) → ZMod 2) :
      H (hadIdx (p * ℓ) z) 0 +
          Codes.Hadamard.hadamard (flatten x) z ≠ 0 ↔
        H (hadIdx (p * ℓ) z) ≠
          hadEncodeₗ (p * ℓ) (flatten x) (hadIdx (p * ℓ) z) := by
    constructor
    · intro hsum heq
      apply hsum
      have hcoord := congrFun heq 0
      rw [hadEncodeₗ_at_idx] at hcoord
      rw [hcoord, CharTwo.add_self_eq_zero]
    · intro hne hsum
      apply hne
      funext u
      have hu : u = 0 := Subsingleton.elim _ _
      subst u
      rw [hadEncodeₗ_at_idx]
      exact CharTwo.add_eq_zero.mp hsum
  calc
    Probability.eventProb (fun z : Fin (p * ℓ) → ZMod 2 =>
        H (hadIdx (p * ℓ) z) 0 +
            Codes.Hadamard.hadamard (flatten x) z ≠ 0) =
      Probability.eventProb (fun z : Fin (p * ℓ) → ZMod 2 =>
        H (hadIdx (p * ℓ) z) ≠
          hadEncodeₗ (p * ℓ) (flatten x) (hadIdx (p * ℓ) z)) := by
        apply congrArg Probability.eventProb
        funext z
        exact propext (hpoint z)
    _ = Probability.eventProb (fun j : Fin (2 ^ (p * ℓ)) =>
        H j ≠ hadEncodeₗ (p * ℓ) (flatten x) j) := by
      exact Probability.eventProb_equiv (hadIdx (p * ℓ)) _ _ (fun z => Iff.rfl)
    _ = PCP.RobustLTC.relativeDistance H (hadEncodeₗ (p * ℓ) (flatten x)) :=
      lemma32_eventProb_disagree_eq_relativeDistance _ _

/-- The characteristic-two cancellation behind completeness: the blockwise sum appears twice. -/
theorem hadIV_parity_cancel (s : ZMod 2) : s + (s + 0) = 0 := by
  simpa using CharTwo.add_self_eq_zero s

/-- The `p+1` bits read on canonical oracles, summed. -/
theorem hadIV_sum_canonical (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ))
    (x : Fin p → Sym (ZMod 2) ℓ) (R : (hadIVData p ℓ).Rand) :
    ∑ t : Fin (p + 1),
        (hadIVData p ℓ).canonical L x ((hadIVData p ℓ).query L R t) 0
      = (∑ i : Fin p, Codes.Hadamard.hadamard (x i) (R.1 i))
        + Codes.Hadamard.hadamard (flatten x) (flatten R.1 + hadRow L R.2) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro i _
    show (hadIVData p ℓ).canonical L x (hadQueryFn p ℓ L R i.castSucc) 0
      = Codes.Hadamard.hadamard (x i) (R.1 i)
    simp only [hadQueryFn, Fin.snoc_castSucc, LinearInnerVerifierData.canonical, Sum.elim_inl,
      hadIVData]
    exact hadEncodeₗ_at_idx ℓ (x i) (R.1 i) 0
  · show (hadIVData p ℓ).canonical L x (hadQueryFn p ℓ L R (Fin.last p)) 0
      = Codes.Hadamard.hadamard (flatten x) (flatten R.1 + hadRow L R.2)
    simp [hadQueryFn, LinearInnerVerifierData.canonical, hadIVData]

/-- **Completeness of Lemma 5.5's verifier**: a canonical oracle tuple
`(E(x₁), …, E(x_p), P(L, x))` with `(x₁,…,x_p) ∈ L` passes on every coin sequence.

This is where `v ⊥ L` (`hadRow_dot_eq_zero`) is used: the `(q₁,…,q_p)` part of the proof probe
reproduces `⊕_i ⟨q_i, x_i⟩`, which cancels in characteristic `2`, and the `v` part contributes `0`
precisely because `v` lies in the row space of `M`. -/
theorem hadIV_completeness (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ))
    (x : Fin p → Sym (ZMod 2) ℓ) (hx : L.Sat (flatten x)) (R : (hadIVData p ℓ).Rand) :
    (hadIVData p ℓ).accepts L R ((hadIVData p ℓ).canonical L x) := by
  show ((hadIVData p ℓ).cond L R).Sat
    ((hadIVData p ℓ).view L ((hadIVData p ℓ).canonical L x) R)
  rw [show (hadIVData p ℓ).cond L R = allOnesCond (ZMod 2) ((p + 1) * 1) from rfl,
    allOnesCond_sat_iff, sum_view_ell_one, hadIV_sum_canonical]
  rw [hadamard_add_query, hadamard_flatten, hadRow_dot_eq_zero L R.2 hx]
  exact hadIV_parity_cancel _

/-- Completeness of the corrected `3p+1`-query verifier.  Honest Hadamard input tables satisfy
all batched BLR equations, while the retained joint equation is the paper's original
row-space-annihilation check. -/
theorem hadBatchedIV_completeness (p ℓ : ℕ)
    (L : LinearConditions (ZMod 2) (p * ℓ))
    (x : Fin p → Sym (ZMod 2) ℓ) (hx : L.Sat (flatten x))
    (R : (hadBatchedIVData p ℓ).Rand) :
    (hadBatchedIVData p ℓ).accepts L R ((hadBatchedIVData p ℓ).canonical L x) := by
  change HadRand p ℓ at R
  have hcanonicalInput (i : Fin p) (q : Fin ℓ → ZMod 2) :
      (hadBatchedIVData p ℓ).canonical L x (Sum.inl (i, hadIdx ℓ q)) 0 =
        Codes.Hadamard.hadamard (x i) q := by
    change hadEncodeₗ ℓ (x i) (hadIdx ℓ q) 0 = _
    exact hadEncodeₗ_at_idx ℓ (x i) q 0
  have hcanonicalProof (z : Fin (p * ℓ) → ZMod 2) :
      (hadBatchedIVData p ℓ).canonical L x (Sum.inr (hadIdx (p * ℓ) z)) 0 =
        Codes.Hadamard.hadamard (flatten x) z := by
    change hadEncodeₗ (p * ℓ) (flatten x) (hadIdx (p * ℓ) z) 0 = _
    exact hadEncodeₗ_at_idx (p * ℓ) (flatten x) z 0
  have hslot0 (i : Fin p) :
      (hadBatchedIVData p ℓ).canonical L x
          (hadBatchedQueryFn p ℓ L R (hadBatchedSlot p i 0)) 0 =
        Codes.Hadamard.hadamard (x i) (R.1 i) := by
    rw [hadBatchedQueryFn_slot]
    convert hcanonicalInput i (R.1 i) using 1 <;> simp [hadBatchedInputQuery]
  have hslot1 (i : Fin p) :
      (hadBatchedIVData p ℓ).canonical L x
          (hadBatchedQueryFn p ℓ L R (hadBatchedSlot p i 1)) 0 =
        Codes.Hadamard.hadamard (x i) (hadBatchedCBlock p ℓ R.2 i) := by
    rw [hadBatchedQueryFn_slot]
    convert hcanonicalInput i (hadBatchedCBlock p ℓ R.2 i) using 1 <;>
      simp [hadBatchedInputQuery]
  have hslot2 (i : Fin p) :
      (hadBatchedIVData p ℓ).canonical L x
          (hadBatchedQueryFn p ℓ L R (hadBatchedSlot p i 2)) 0 =
        Codes.Hadamard.hadamard (x i) (R.1 i + hadBatchedCBlock p ℓ R.2 i) := by
    rw [hadBatchedQueryFn_slot]
    convert hcanonicalInput i (R.1 i + hadBatchedCBlock p ℓ R.2 i) using 1 <;>
      simp [hadBatchedInputQuery]
  have hproofSlot :
      (hadBatchedIVData p ℓ).canonical L x
          (hadBatchedQueryFn p ℓ L R (Fin.last (3 * p))) 0 =
        Codes.Hadamard.hadamard (flatten x) (flatten R.1 + hadRow L R.2) := by
    rw [hadBatchedQueryFn_last]
    exact hcanonicalProof (flatten R.1 + hadRow L R.2)
  show ((hadBatchedIVData p ℓ).cond L R).Sat
    ((hadBatchedIVData p ℓ).view L ((hadBatchedIVData p ℓ).canonical L x) R)
  change (⟨fun r s =>
    hadBatchedCondMatrix p
      ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm r).1
      ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm s).1⟩ :
        LinearConditions (ZMod 2) ((3 * p + 1) * 1)).Sat
      ((hadBatchedIVData p ℓ).view L ((hadBatchedIVData p ℓ).canonical L x) R)
  rw [hadBatchedCond_sat_iff_full]
  constructor
  · intro i
    simp only [hadBatchedScalarView, LinearInnerVerifierData.view,
      Equiv.symm_apply_apply]
    change (hadBatchedIVData p ℓ).canonical L x
          (hadBatchedQueryFn p ℓ L R (hadBatchedSlot p i 0)) 0 +
        (hadBatchedIVData p ℓ).canonical L x
          (hadBatchedQueryFn p ℓ L R (hadBatchedSlot p i 1)) 0 +
      (hadBatchedIVData p ℓ).canonical L x
        (hadBatchedQueryFn p ℓ L R (hadBatchedSlot p i 2)) 0 = 0
    rw [hslot0, hslot1, hslot2]
    rw [hadamard_add_query]
    calc
      _ = (Codes.Hadamard.hadamard (x i) (R.1 i) +
            Codes.Hadamard.hadamard (x i) (R.1 i)) +
          (Codes.Hadamard.hadamard (x i) (hadBatchedCBlock p ℓ R.2 i) +
            Codes.Hadamard.hadamard (x i) (hadBatchedCBlock p ℓ R.2 i)) := by abel
      _ = 0 := by simp only [CharTwo.add_self_eq_zero, zero_add]
  · simp only [hadBatchedScalarView, LinearInnerVerifierData.view,
      Equiv.symm_apply_apply]
    change (∑ i : Fin p, (hadBatchedIVData p ℓ).canonical L x
          (hadBatchedQueryFn p ℓ L R (hadBatchedSlot p i 0)) 0) +
        (hadBatchedIVData p ℓ).canonical L x
          (hadBatchedQueryFn p ℓ L R (Fin.last (3 * p))) 0 = 0
    simp_rw [hslot0]
    rw [hproofSlot]
    rw [hadamard_add_query, hadamard_flatten, hadRow_dot_eq_zero L R.2 hx]
    exact hadIV_parity_cancel _

/-! ### The exact paper rejection expression -/

/-- **The parity-defect form of Lemma 5.5's test**: the rejection probability of the printed
verifier `hadIVData` is the probability over the coins `(q, c)` that
`∑ᵢ X_i(q_i) + X_{p+1}(flatten q + v) ≠ 0`, with `v = hadRow L c`. This is the rejection
expression the paper's BLR and self-correction analysis starts from. -/
theorem hadIV_rejProb_eq_parityDefect
    (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ))
    (X : OracleIdx p (hadIVData p ℓ).n (hadIVData p ℓ).N → Sym (ZMod 2) 1) :
    (hadIVData p ℓ).rejProb L X =
      Probability.eventProb (fun R : (hadIVData p ℓ).Rand =>
        ¬ ((∑ i : Fin p,
            X (Sum.inl (i, hadIdx ℓ (R.1 i))) 0) +
          X (Sum.inr (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2))) 0 = 0)) := by
  unfold LinearInnerVerifierData.rejProb
  apply congrArg Probability.eventProb
  funext R
  have hsum :
      ∑ t : Fin (p + 1),
          X ((hadIVData p ℓ).query L R t) 0 =
        (∑ i : Fin p, X (Sum.inl (i, hadIdx ℓ (R.1 i))) 0) +
          X (Sum.inr (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2))) 0 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro i _
      simp [hadIVData, hadQueryFn]
    · simp [hadIVData, hadQueryFn]
  have haccept :
      (hadIVData p ℓ).accepts L R X ↔
        (∑ i : Fin p, X (Sum.inl (i, hadIdx ℓ (R.1 i))) 0) +
            X (Sum.inr (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2))) 0 = 0 := by
    show ((hadIVData p ℓ).cond L R).Sat
      ((hadIVData p ℓ).view L X R) ↔ _
    rw [show (hadIVData p ℓ).cond L R = allOnesCond (ZMod 2) ((p + 1) * 1) from rfl,
      allOnesCond_sat_iff, sum_view_ell_one, hsum]
  simp only [haccept]

/-- The rejection event of the corrected verifier: the rejection probability is the probability
over `HadRand` that some input BLR equation `X_i(q_i) + X_i(c_i) = X_i(q_i + c_i)` fails or the
parity equation of the printed verifier fails. -/
theorem hadBatchedIV_rejProb_eq_blrOrConsistencyDefect
    (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ))
    (X : OracleIdx p (hadBatchedIVData p ℓ).n (hadBatchedIVData p ℓ).N →
      Sym (ZMod 2) 1) :
    (hadBatchedIVData p ℓ).rejProb L X =
      Probability.eventProb (fun R : HadRand p ℓ =>
        (∃ i : Fin p,
          X (Sum.inl (i, hadIdx ℓ (R.1 i))) 0 +
              X (Sum.inl (i, hadIdx ℓ (hadBatchedCBlock p ℓ R.2 i))) 0 ≠
            X (Sum.inl
              (i, hadIdx ℓ (R.1 i + hadBatchedCBlock p ℓ R.2 i))) 0) ∨
        (∑ i : Fin p, X (Sum.inl (i, hadIdx ℓ (R.1 i))) 0) +
            X (Sum.inr
              (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2))) 0 ≠ 0) := by
  unfold LinearInnerVerifierData.rejProb
  apply congrArg Probability.eventProb
  funext R
  change HadRand p ℓ at R
  have haccept :
      (hadBatchedIVData p ℓ).accepts L R X ↔
        (∀ i : Fin p,
          X (Sum.inl (i, hadIdx ℓ (R.1 i))) 0 +
              X (Sum.inl (i, hadIdx ℓ (hadBatchedCBlock p ℓ R.2 i))) 0 +
                X (Sum.inl
                  (i, hadIdx ℓ (R.1 i + hadBatchedCBlock p ℓ R.2 i))) 0 = 0) ∧
        (∑ i : Fin p, X (Sum.inl (i, hadIdx ℓ (R.1 i))) 0) +
            X (Sum.inr
              (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2))) 0 = 0 := by
    show ((hadBatchedIVData p ℓ).cond L R).Sat
        ((hadBatchedIVData p ℓ).view L X R) ↔ _
    change (⟨fun r s =>
      hadBatchedCondMatrix p
        ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm r).1
        ((finProdFinEquiv (m := 3 * p + 1) (n := 1)).symm s).1⟩ :
          LinearConditions (ZMod 2) ((3 * p + 1) * 1)).Sat
        ((hadBatchedIVData p ℓ).view L X R) ↔ _
    rw [hadBatchedCond_sat_iff_full]
    simp [hadBatchedScalarView, LinearInnerVerifierData.view,
      hadBatchedIVData, hadBatchedInputQuery, hadBatchedQueryFn_slot,
      hadBatchedQueryFn_last]
  apply propext
  rw [haccept]
  simp only [not_and_or, not_forall]
  apply or_congr
  · apply exists_congr
    intro i
    constructor
    · intro h hab
      apply h
      rw [hab, CharTwo.add_self_eq_zero]
    · intro h hzero
      exact h (CharTwo.add_eq_zero.mp hzero)
  · rfl

/-! ### Soundness: the Boolean BLR correction -/

/-- The Boolean BLR step, in the distance language of Definition 5.1: for every
`f : F₂^m → F₂` some additive `g` exists, and the distance of `f` to the additive functions is at
most the probability over independent uniform `(x, y)` that `f x + f y ≠ f (x + y)`.

The proof applies `PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2` (some
linear functional agrees with `f` with probability at least the BLR acceptance probability) and
takes complements. This is the paper's first soundness step. -/
theorem blr_distanceToAdditive_zmod2 {m : ℕ}
    (f : (Fin m → ZMod 2) → ZMod 2) :
    ∃ g ∈ additiveFns (Fin m → ZMod 2) (ZMod 2),
      PCP.RobustLTC.distanceToCode
          (additiveFns (Fin m → ZMod 2) (ZMod 2)) f ≤
        Probability.eventProb (fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) =>
          ¬ (f p.1 + f p.2 = f (p.1 + p.2))) := by
  obtain ⟨L, hL⟩ :=
    PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2 f
  let g : (Fin m → ZMod 2) → ZMod 2 := L
  have hg : g ∈ additiveFns (Fin m → ZMod 2) (ZMod 2) := by
    intro x y
    change L (x + y) = L x + L y
    simpa using (L.map_add x y).symm
  refine ⟨g, hg, ?_⟩
  have hle := PCP.RobustLTC.distanceToCode_le
    (C := additiveFns (Fin m → ZMod 2) (ZMod 2)) (r := f) (c := g) hg
  have hdist :
      PCP.RobustLTC.relativeDistance f g =
        Probability.eventProb (fun x : Fin m → ZMod 2 => f x ≠ g x) := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
    rw [eventProb_eq_card_div]
  have hcomp := Probability.eventProb_not_eq_one_sub
    (fun x : Fin m → ZMod 2 => f x = g x)
  have hagree :
      Probability.eventProb (fun x : Fin m → ZMod 2 => f x = g x) =
        DHK.HadLintest.linearAgreementProb f L := rfl
  have hne :
      Probability.eventProb (fun x : Fin m → ZMod 2 => f x ≠ g x) =
        1 - DHK.HadLintest.linearAgreementProb f L := by
    rw [hcomp, hagree]
  have hacc :
      DHK.HadLintest.globalBLRAcceptProb f =
        1 - Probability.eventProb (fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) =>
          ¬ (f p.1 + f p.2 = f (p.1 + p.2))) := by
    unfold DHK.HadLintest.globalBLRAcceptProb
    rw [Probability.eventProb_not_eq_one_sub]
    ring
  rw [hdist, hne] at hle
  linarith [hle, hL, hacc]

/-- **The BLR ingredient of the proof of Lemma 5.5**, instantiated at the group `F₂^m` and the
field `F₂`, which is exactly the setting of the Hadamard proof oracle `X_{p+1} : F₂^{pℓ} → F₂`.

The constant is `1`: the distance-to-additive-code bound is no weaker than the BLR rejection
probability. -/
theorem blr_soundness_at_hadamard :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ f : (Fin m → ZMod 2) → ZMod 2,
      c * PCP.RobustLTC.distanceToCode (additiveFns (Fin m → ZMod 2) (ZMod 2)) f
        ≤ Probability.eventProb fun q : (Fin m → ZMod 2) × (Fin m → ZMod 2) =>
            ¬ (f q.1 + f q.2 = f (q.1 + q.2)) := by
  refine ⟨1, one_pos, fun m f => ?_⟩
  obtain ⟨g, hg, hdist⟩ := blr_distanceToAdditive_zmod2 f
  simpa using hdist

/-- **Augmented soundness of the corrected Lemma 5.5 verifier**: there is `γ > 0` (the proof takes
`γ = 1/3`) such that for all `p, ℓ, L` and oracles `X`,
`γ · min(1/4, minEpsilon L X) ≤ rejProb L X` for `hadBatchedIVData p ℓ`.

The corrected verifier batches one BLR equation for every input table with the paper's
consistency equation. Independence of the BLR pairs bounds the total input correction by twice the
rejection probability. The affine shear then either detects a violated row of `L` with
probability `1/2`, or identifies the rejection probability with the distance of the proof table
from the Hadamard encoding of the corrected tuple. The paper gives no explicit constant. -/
theorem hadIV_augmented_soundness :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (p ℓ : ℕ) (L : LinearConditions (ZMod 2) (p * ℓ))
      (X : OracleIdx p (hadBatchedIVData p ℓ).n (hadBatchedIVData p ℓ).N → Sym (ZMod 2) 1),
      γ * min ((1 : ℝ) / 2 / 2) ((hadBatchedIVData p ℓ).minEpsilon L X)
        ≤ (hadBatchedIVData p ℓ).rejProb L X := by
  classical
  refine ⟨1 / 3, by norm_num, ?_⟩
  intro p ℓ L X
  let r : ℝ := (hadBatchedIVData p ℓ).rejProb L X
  by_cases hhigh : (1 / 12 : ℝ) ≤ r
  · have hmin : min ((1 : ℝ) / 2 / 2) ((hadBatchedIVData p ℓ).minEpsilon L X) ≤
        (1 / 4 : ℝ) := by
      calc
        min ((1 : ℝ) / 2 / 2) ((hadBatchedIVData p ℓ).minEpsilon L X) ≤
            ((1 : ℝ) / 2 / 2) := min_le_left _ _
        _ = (1 / 4 : ℝ) := by norm_num
    change (1 / 3 : ℝ) *
        min ((1 : ℝ) / 2 / 2) ((hadBatchedIVData p ℓ).minEpsilon L X) ≤ r
    nlinarith
  · have hlow : r < (1 / 12 : ℝ) := lt_of_not_ge hhigh
    let f : Fin p → (Fin ℓ → ZMod 2) → ZMod 2 :=
      fun i q => X (Sum.inl (i, hadIdx ℓ q)) 0
    let H : Fin (2 ^ (p * ℓ)) → Sym (ZMod 2) 1 :=
      fun j => X (Sum.inr j)
    let A : Fin p → (Fin ℓ → ZMod 2) → (Fin ℓ → ZMod 2) → Prop :=
      fun i q c => f i q + f i c ≠ f i (q + c)
    let U : HadRand p ℓ → Prop := fun R =>
      ∃ i, A i (R.1 i) (hadBatchedCBlock p ℓ R.2 i)
    let C : HadRand p ℓ → Prop := fun R =>
      (∑ i : Fin p, f i (R.1 i)) +
          H (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2)) 0 ≠ 0
    have hr_eq : r = Probability.eventProb (fun R : HadRand p ℓ => U R ∨ C R) := by
      simpa [r, U, C, A, f, H, hadBatchedCBlock] using
        hadBatchedIV_rejProb_eq_blrOrConsistencyDefect p ℓ L X
    have hU_le : Probability.eventProb U ≤ r := by
      rw [hr_eq]
      exact Probability.eventProb_mono fun R hR => Or.inl hR
    have hC_le : Probability.eventProb C ≤ r := by
      rw [hr_eq]
      exact Probability.eventProb_mono fun R hR => Or.inr hR
    have hr_nonneg : 0 ≤ r := by
      rw [hr_eq]
      exact Probability.eventProb_nonneg _
    have hU_half : Probability.eventProb U ≤ (1 / 2 : ℝ) := by
      linarith
    have hcorrect : ∀ i : Fin p, ∃ x : Fin ℓ → ZMod 2,
        Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
            f i q ≠ Codes.Hadamard.hadamard x q) ≤
          Probability.eventProb (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) =>
            A i z.1 z.2) := by
      intro i
      obtain ⟨Lin, hLin⟩ :=
        PCP.ABSSW.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2 (f i)
      let E := DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) ℓ
      let x : Fin ℓ → ZMod 2 := E.symm Lin
      have hEx : E x = Lin := E.apply_symm_apply Lin
      have hLin_apply : ∀ q : Fin ℓ → ZMod 2,
          Lin q = Codes.Hadamard.hadamard x q := by
        intro q
        calc
          Lin q = E x q := congrArg (fun M => M q) hEx.symm
          _ = ∑ j : Fin ℓ, q j * x j :=
            DHK.HadLintest.hadAmbientDualEquiv_apply_apply x q
          _ = Codes.Hadamard.hadamard x q := rfl
      have haccept : DHK.HadLintest.globalBLRAcceptProb (f i) =
          1 - Probability.eventProb
            (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2) := by
        rw [DHK.HadLintest.globalBLRAcceptProb]
        have hgood :
            (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) =>
              f i z.1 + f i z.2 = f i (z.1 + z.2)) =
              fun z => ¬ A i z.1 z.2 := by
          funext z
          simp only [A, not_not]
        rw [hgood, Probability.eventProb_not_eq_one_sub]
      have hagreement : DHK.HadLintest.linearAgreementProb (f i) Lin =
          1 - Probability.eventProb (fun q : Fin ℓ → ZMod 2 => f i q ≠ Lin q) := by
        rw [DHK.HadLintest.linearAgreementProb]
        have hgood :
            (fun q : Fin ℓ → ZMod 2 => f i q = Lin q) =
              fun q => ¬ (f i q ≠ Lin q) := by
          funext q
          simp only [not_not]
        rw [hgood, Probability.eventProb_not_eq_one_sub]
      have hdisagreement :
          Probability.eventProb (fun q : Fin ℓ → ZMod 2 => f i q ≠ Lin q) ≤
            Probability.eventProb
              (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2) := by
        rw [haccept, hagreement] at hLin
        linarith
      refine ⟨x, ?_⟩
      simpa only [← hLin_apply] using hdisagreement
    choose x hx using hcorrect
    have hU_pair : Probability.eventProb U =
        Probability.eventProb (fun R : HadRand p ℓ =>
          ∃ i, A i (R.1 i) (fun j => R.2 (finProdFinEquiv (i, j)))) := by
      apply congrArg Probability.eventProb
      funext R
      rfl
    have hsum_blr :
        ∑ i, Probability.eventProb
            (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2) ≤
          2 * Probability.eventProb U := by
      rw [hU_pair]
      apply sum_eventProb_le_two_mul_eventProb_hadRand_exists_pair A
      rw [← hU_pair]
      exact hU_half
    have hsum_correction :
        ∑ i, Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
            f i q ≠ Codes.Hadamard.hadamard (x i) q) ≤ 2 * r := by
      calc
        ∑ i, Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
            f i q ≠ Codes.Hadamard.hadamard (x i) q) ≤
            ∑ i, Probability.eventProb
              (fun z : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) => A i z.1 z.2) := by
          exact Finset.sum_le_sum fun i _ => hx i
        _ ≤ 2 * Probability.eventProb U := hsum_blr
        _ ≤ 2 * r := by nlinarith
    have hcoordProb (i : Fin p) :
        Probability.eventProb (fun R : HadRand p ℓ =>
            f i (R.1 i) ≠ Codes.Hadamard.hadamard (x i) (R.1 i)) =
          Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
            f i q ≠ Codes.Hadamard.hadamard (x i) q) := by
      let eQ := Equiv.piSplitAt i (fun _ : Fin p => Fin ℓ → ZMod 2)
      let e : HadRand p ℓ ≃
          (((Fin ℓ → ZMod 2) ×
            ((j : {j : Fin p // j ≠ i}) → Fin ℓ → ZMod 2)) ×
            (Fin (p * ℓ) → ZMod 2)) :=
        Equiv.prodCongr eQ (Equiv.refl _)
      calc
        Probability.eventProb (fun R : HadRand p ℓ =>
            f i (R.1 i) ≠ Codes.Hadamard.hadamard (x i) (R.1 i)) =
            Probability.eventProb (fun R :
              (((Fin ℓ → ZMod 2) ×
                ((j : {j : Fin p // j ≠ i}) → Fin ℓ → ZMod 2)) ×
                (Fin (p * ℓ) → ZMod 2)) =>
              f i R.1.1 ≠ Codes.Hadamard.hadamard (x i) R.1.1) := by
          apply Probability.eventProb_equiv e
          intro R
          simp [e, eQ, Equiv.piSplitAt_apply]
        _ = _ := by
          rw [Probability.eventProb_prod_eq_avg_right]
          simp_rw [Probability.eventProb_const]
          change Probability.eventProb
              (fun qr : (Fin ℓ → ZMod 2) ×
                ((j : {j : Fin p // j ≠ i}) → Fin ℓ → ZMod 2) =>
                f i qr.1 ≠ Codes.Hadamard.hadamard (x i) qr.1) = _
          rw [Probability.eventProb_prod_eq_avg_right]
          simp_rw [Probability.eventProb_const]
          rfl
    let D : HadRand p ℓ → Prop := fun R =>
      ∃ i, f i (R.1 i) ≠ Codes.Hadamard.hadamard (x i) (R.1 i)
    have hD_le : Probability.eventProb D ≤ 2 * r := by
      calc
        Probability.eventProb D ≤
            ∑ i, Probability.eventProb (fun R : HadRand p ℓ =>
              f i (R.1 i) ≠ Codes.Hadamard.hadamard (x i) (R.1 i)) := by
          simpa [D] using Probability.eventProb_exists_le_sum
            (fun i (R : HadRand p ℓ) =>
              f i (R.1 i) ≠ Codes.Hadamard.hadamard (x i) (R.1 i))
        _ = ∑ i, Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
            f i q ≠ Codes.Hadamard.hadamard (x i) q) := by
          exact Finset.sum_congr rfl fun i _ => hcoordProb i
        _ ≤ 2 * r := hsum_correction
    let G : HadRand p ℓ → Prop := fun R =>
      (∑ i : Fin p, Codes.Hadamard.hadamard (x i) (R.1 i)) +
          H (hadIdx (p * ℓ) (flatten R.1 + hadRow L R.2)) 0 ≠ 0
    have hG_imp (R : HadRand p ℓ) : G R → C R ∨ D R := by
      intro hG
      by_cases hC : C R
      · exact Or.inl hC
      · right
        by_contra hD
        simp only [D, not_exists, not_ne_iff] at hD
        simp only [C, not_ne_iff] at hC
        apply hG
        have hsum :
            (∑ i : Fin p, Codes.Hadamard.hadamard (x i) (R.1 i)) =
              ∑ i : Fin p, f i (R.1 i) := by
          exact Finset.sum_congr rfl fun i _ => (hD i).symm
        rw [hsum]
        exact hC
    have hG_le : Probability.eventProb G ≤ 3 * r := by
      calc
        Probability.eventProb G ≤ Probability.eventProb (fun R : HadRand p ℓ => C R ∨ D R) :=
          Probability.eventProb_mono hG_imp
        _ ≤ Probability.eventProb C + Probability.eventProb D := Probability.eventProb_or_le C D
        _ ≤ 3 * r := by nlinarith
    have hsat : L.Sat (flatten x) := by
      by_contra hnotSat
      have hhalfG : Probability.eventProb G = (1 / 2 : ℝ) := by
        simpa [G, H] using
          eventProb_hadConsistency_eq_half_of_not_sat L x
            (fun z => H (hadIdx (p * ℓ) z) 0) hnotSat
      nlinarith [hG_le]
    have hproof :
        PCP.RobustLTC.relativeDistance H (hadEncodeₗ (p * ℓ) (flatten x)) ≤ 3 * r := by
      have hproofEq := eventProb_hadConsistency_eq_proofDistance_of_sat L x H hsat
      rw [← hproofEq]
      simpa [G] using hG_le
    have hinputDistance (i : Fin p) :
        PCP.RobustLTC.relativeDistance
            (fun j => X (Sum.inl (i, j))) (hadEncodeₗ ℓ (x i)) ≤ 3 * r := by
      have hpoint (q : Fin ℓ → ZMod 2) :
          f i q ≠ Codes.Hadamard.hadamard (x i) q ↔
            (fun j => X (Sum.inl (i, j))) (hadIdx ℓ q) ≠
              hadEncodeₗ ℓ (x i) (hadIdx ℓ q) := by
        constructor
        · intro hne heq
          apply hne
          have hcoord := congrFun heq 0
          simpa [f] using hcoord
        · intro hne hbit
          apply hne
          funext u
          have hu : u = 0 := Subsingleton.elim _ _
          subst u
          simpa [f] using hbit
      have hdistEq :
          PCP.RobustLTC.relativeDistance
              (fun j => X (Sum.inl (i, j))) (hadEncodeₗ ℓ (x i)) =
            Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
              f i q ≠ Codes.Hadamard.hadamard (x i) q) := by
        calc
          PCP.RobustLTC.relativeDistance
              (fun j => X (Sum.inl (i, j))) (hadEncodeₗ ℓ (x i)) =
              Probability.eventProb (fun j : Fin (2 ^ ℓ) =>
                (fun k => X (Sum.inl (i, k))) j ≠ hadEncodeₗ ℓ (x i) j) :=
            (lemma32_eventProb_disagree_eq_relativeDistance _ _).symm
          _ = Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
              f i q ≠ Codes.Hadamard.hadamard (x i) q) := by
            exact (Probability.eventProb_equiv (hadIdx ℓ) _ _ hpoint).symm
      rw [hdistEq]
      have hsingle :
          Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
              f i q ≠ Codes.Hadamard.hadamard (x i) q) ≤
            ∑ j, Probability.eventProb (fun q : Fin ℓ → ZMod 2 =>
              f j q ≠ Codes.Hadamard.hadamard (x j) q) := by
        exact Finset.single_le_sum
          (fun j _ => Probability.eventProb_nonneg
            (fun q : Fin ℓ → ZMod 2 =>
              f j q ≠ Codes.Hadamard.hadamard (x j) q))
          (Finset.mem_univ i)
      nlinarith [hsum_correction, hr_nonneg]
    have hepsilon : (hadBatchedIVData p ℓ).epsilon L X x ≤ 3 * r := by
      unfold LinearInnerVerifierData.epsilon
      apply Finset.sup'_le
      intro t _
      induction t using Fin.lastCases with
      | last =>
          simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_last]
          simpa only [hadBatchedIVData, H] using hproof
      | cast i =>
          simp only [LinearInnerVerifierData.relDistAt, Fin.snoc_castSucc]
          change @LE.le ℝ Real.instLE
            (PCP.RobustLTC.relativeDistance
              (fun j => X (Sum.inl (i, j))) (hadEncodeₗ ℓ (x i))) (3 * r)
          exact hinputDistance i
    have hminEpsilon : (hadBatchedIVData p ℓ).minEpsilon L X ≤ 3 * r := by
      calc
        (hadBatchedIVData p ℓ).minEpsilon L X ≤
            (hadBatchedIVData p ℓ).epsilon L X x :=
          Finset.inf'_le _ (mem_satTuples.mpr hsat)
        _ ≤ 3 * r := hepsilon
    change (1 / 3 : ℝ) *
        min ((1 : ℝ) / 2 / 2) ((hadBatchedIVData p ℓ).minEpsilon L X) ≤ r
    have hmin_le :
        min ((1 : ℝ) / 2 / 2) ((hadBatchedIVData p ℓ).minEpsilon L X) ≤ 3 * r :=
      le_trans (min_le_right _ _) hminEpsilon
    nlinarith

/-! ## Lemma 5.5 -/

/-- **Corrected Lemma 5.5**: there is a `γ > 0` such that for every pair of
integers `p, ℓ` there exists an `(F₂, (p,ℓ) → (3p+1,1), ½, γ)`-linear inner verifier whose
encoding has length `2^ℓ`, whose proofs have length `2^{pℓ}`, and which uses `2pℓ` random bits.

The additional `2p` queries batch one BLR equation per input table into the original consistency
test; no additional randomness is used. -/
theorem lemma55 :
    ∃ γ : ℝ, 0 < γ ∧ ∀ p ℓ : ℕ,
      ∃ V : LinearInnerVerifier (ZMod 2) p ℓ (3 * p + 1) 1 (1 / 2) γ,
        V.n = 2 ^ ℓ ∧ V.N = 2 ^ (p * ℓ) ∧ Fintype.card V.Rand = 2 ^ (2 * (p * ℓ)) := by
  obtain ⟨γ, hγ, hsound⟩ := hadIV_augmented_soundness
  refine ⟨γ, hγ, fun p ℓ => ?_⟩
  let V : LinearInnerVerifier (ZMod 2) p ℓ (3 * p + 1) 1 (1 / 2) γ :=
    { toLinearInnerVerifierData := hadBatchedIVData p ℓ
      δ_pos := by norm_num
      γ_pos := hγ
      n_pos := Nat.two_pow_pos ℓ
      E_dist := hadIV_E_dist p ℓ
      completeness := fun L x hx R => hadBatchedIV_completeness p ℓ L x hx R
      augmented_soundness := hsound p ℓ }
  exact ⟨V, rfl, rfl, card_hadRand p ℓ⟩

end

end
end PCP.GoldreichSudan
