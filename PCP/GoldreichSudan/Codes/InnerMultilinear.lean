import PCP.GoldreichSudan.Codes.TruncatedFS
import Codes.ReedMuller.Distance
import PCP.RobustLTC.MProduct
import PCP.ABSSW.LDT.Weighted
import Grassmann.Affine.BLR.AdditiveRobust
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Lagrange

/-!
# Goldreich–Sudan §3.3 — decreasing the alphabet size (the multilinear inner code)

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes §3.3, "Decreasing the alphabet size": the inner code
`𝒞' : F^{k'} → F^{n'}` that maps a `d'`-linear form in the `d'` variable blocks
`{z_i^{(1)}}, …, {z_i^{(d')}}` (each of size `h`) to its values under *all* assignments to those
`d'·h` variables, so that `k' = h^{d'}` and `n' = |F|^{d'h}`; its codeword
test; Lemma 3.2; and the concatenation of the truncated FS-code of
`PCP.GoldreichSudan.Codes.TruncatedFS` with `𝒞'`, including footnote 7's evaluation
identity.

## Modeling choices

* **Coefficient index `[h]^{d'}` is `MlIndex h d' = Fin d' → Fin h`** and an **assignment is
  `MlAssign F h d' = Fin d' → Fin h → F`** (block index first, variable index second), so that
  `a j i` is GS's `a_i^{(j)}`. Codeword coordinates are therefore indexed by `MlAssign F h d'`
  itself rather than by `Fin n'`; `innerCode` transports along `Fintype.equivFin` when a `Code`
  value with `Fin`-indexed coordinates is required.
* **`[h]` is `Fin h`, i.e. `{0, …, h−1}`, not GS's `{1, …, h}`.** Every occurrence of `i − 1` in
  GS's exponents therefore becomes plain `i`, and the base-`h` place
  value `∑_j i_j h^j` is literally mathlib's `finFunctionFinEquiv`.
* **The block-linearity test fixes the *other* blocks at `r`, not at `0`.** See "Defects" below.
* **The total-degree and BLR soundness results are proved** at explicit finite parameters.
  `totalDegreeTest_soundness` is a word-only barycentric line test under
  `100000 * (d' + 1)^3 ≤ |F|`; `blr_soundness` is the uniform finite additive-stability
  converse with coefficient `1/6`. The total-degree random space is coded by `Fin (|F|)` so it
  also fits `LocallyTestable`, whose random space lives in universe `0`, while preserving the field-valued line
  distribution.

## Defects in §3.3 as written

* **GS §3.3, the second query of the `j`-th linearity check.** GS compares
  `v_{r̄} + v_{(0,…,0,s^{(j)},0,…,0)}` with `v_{t̄}`. Taken literally the second query zeroes every
  block other than `j`, and for `d' ≥ 2` every codeword has value `0` there
  (`mlEncode_blockOnly_eq_zero` below proves exactly this), so the literal test would reject
  every codeword whose value at `r̄` differs from its value at `t̄`. The intended test — the BLR
  linearity test applied to the block-`j` restriction of the codeword, with the other blocks
  *frozen at* `r̄` — is what is formalized here as `blockLinAccepts`; `mlEncode_blockLin` proves
  its perfect completeness. The query count `3d'` of GS §3.3 is unaffected
  (`ERRATA.md` E32).
* **Proof of GS Lemma 3.2, "the expected fractional distance ... is at least `0.9 − 0.5 = 0.4`".**
  The `0.9` is the probability that non-linearity of `p'` in block `j` survives a random
  assignment to the other blocks; turning that into a *distance* lower bound of `0.9` silently
  uses that a low-degree polynomial which is non-linear in block `j` is `(1 − d'/|F|)`-far from
  linear, i.e. reuses the same `1 − d'/|F| > 0.9` estimate a second time. Both steps are
  recorded, abstractly, in `residual_dist_ge` and `reverse_markov` (`ERRATA.md` E152).

## Main definitions

* `MlIndex`, `MlAssign`, `mlEncode`, `mlEncodeₗ` — the inner code `𝒞'`.
* `innerCodewords`, `innerCode` — `𝒞'` as a set of words and as a `Code F (h^{d'}) (|F|^{d'h})`.
* `basePlace`, `digitEquiv`, `powAssign` — base-`h` place value and footnote 7's assignment
  `a_i^{(j)} = t^{i h^{j}}`.
* `msgUniPoly`, `coeffVec` — the univariate polynomial of degree `≤ h^{d'} − 1` whose coefficient
  list is an inner-code message.
* `blockSet`, `blockLinAccepts`, `innerRejProb`, `innerLinTester` — the `j`-th linearity check of
  GS §3.3, its rejection probability, and its packaging as a `LinearCodewordTester`.
* `innerQueryCount`, `concatQueryCount` — `3d' + d' + 2` and the `O(d')`
  query count of the concatenated test.
* `mlPoly`, `lowDegFns` — the inner codeword as a `d'h`-variate polynomial of total degree `≤ d'`,
  and the set the total-degree test tests membership in.
* `mlLinePoly` — the restriction of a codeword to a line, used for self-correction.
* `concatEncode` — the concatenated code, outer truncated FS ∘ inner `𝒞'`.

## Main results

* `mlEncode_linear`, `innerCode_isLinearCode` — **`F`-linearity of the inner code**
  ("the inner-code is linear (over `F`)").
* `mlEncode_bilinear` — the `d' = 2` warm-up, `v = ∑_{i,j} c_{i,j} a_i b_j`.
* `card_mlIndex`, `card_mlAssign` — `k' = h^{d'}` and `n' = |F|^{d'h}`.
* `footnote7` — **the evaluation identity of footnote 7**:
  `q'(t) = 𝒞'(q')` evaluated at the assignment `a_i^{(j)} = t^{i·h^{j}}`, because
  `∏_j t^{i_j h^{j}} = t^{∑_j i_j h^{j}}`, with the underlying base-`h` digit
  bijection `digitEquiv` and the polynomial form `msgUniPoly_eval`.
* `msgUniPoly_coeffVec` — every univariate polynomial of degree `< h^{d'}` is the message of an
  inner codeword.
* `mlEncode_blockLin`, `innerLinTester_perfectCompleteness` — perfect completeness of the `j`-th
  linearity check.
* `mlEncode_blockOnly_eq_zero` — the defect in GS §3.3 recorded as a theorem.
* `mlPoly_totalDegree_le`, `mlPoly_eval` — an inner codeword is a `d'h`-variate polynomial of
  total degree `≤ d'`.
* `mlEncode_selfCorrect` — **self-correction by interpolation**: the value of
  a codeword at any assignment is a fixed linear combination of its values at `d' + 1` points of
  any line through it.
* `lemma3_2` — **Lemma 3.2** is proved at the explicit finite regime
  `0 < d'` and `100000 * (d' + 1)^3 ≤ |F|`; its proof combines the
  total-degree and BLR soundness results.
* `residual_dist_ge`, `reverse_markov` — the elementary counting steps of GS's proof of Lemma 3.2
  (`0.9 − 0.5 = 0.4`, and "with probability at least 0.2 the residual is 0.2-far").
-/

namespace PCP.GoldreichSudan
section

universe u

open scoped BigOperators

noncomputable section

/-! ### The inner code `𝒞'` -/

/-- **The coefficient index `[h]^{d'}`**: a `d'`-linear form in the variable
blocks `{z_i^{(1)}}, …, {z_i^{(d')}}` has coefficients `(c_{i_1,…,i_{d'}})_{i_1,…,i_{d'} ∈ [h]}`.

Here `[h]` is `Fin h = {0, …, h−1}` rather than GS's `{1, …, h}`. -/
abbrev MlIndex (h d' : ℕ) : Type := Fin d' → Fin h

/-- **An assignment to the `d'·h` variables**: `a j i` is GS's `a_i^{(j)}`. -/
abbrev MlAssign (F : Type*) (h d' : ℕ) := Fin d' → Fin h → F

variable {F : Type*} [Field F] {h d' : ℕ}

/-- **The inner code `𝒞' : F^{k'} → F^{n'}`**: the coefficient sequence
`(c_{i_1,…,i_{d'}})` is mapped to the sequence of values
`v_{ā} = ∑_{i_1,…,i_{d'} ∈ [h]} c_{i_1,…,i_{d'}} · ∏_{j=1}^{d'} a_{i_j}^{(j)}`
of the corresponding `d'`-linear form under all assignments `ā`. -/
def mlEncode (c : MlIndex h d' → F) (a : MlAssign F h d') : F :=
  ∑ i : MlIndex h d', c i * ∏ j : Fin d', a j (i j)

/-- The set of inner codewords, i.e. the range of `𝒞'`. -/
def innerCodewords (F : Type*) [Field F] (h d' : ℕ) : Set (MlAssign F h d' → F) :=
  Set.range (mlEncode (F := F) (h := h) (d' := d'))

theorem mlEncode_mem_innerCodewords (c : MlIndex h d' → F) :
    mlEncode c ∈ innerCodewords F h d' :=
  ⟨c, rfl⟩

/-- **The inner code as an `F`-linear map** ("the inner-code is linear (over
`F`)"). -/
def mlEncodeₗ (F : Type*) [Field F] (h d' : ℕ) :
    (MlIndex h d' → F) →ₗ[F] (MlAssign F h d' → F) where
  toFun := mlEncode
  map_add' c c' := by
    funext a
    simp only [mlEncode, Pi.add_apply, add_mul]
    exact Finset.sum_add_distrib
  map_smul' α c := by
    funext a
    simp only [mlEncode, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_assoc]

@[simp] theorem mlEncodeₗ_apply (c : MlIndex h d' → F) : mlEncodeₗ F h d' c = mlEncode c := rfl

/-- **`F`-linearity of the inner code**, in GS's own display shape: for all
`α', α'' ∈ F`, `𝒞'(α'c' + α''c'') = α'𝒞'(c') + α''𝒞'(c'')`. -/
theorem mlEncode_linear (α β : F) (c c' : MlIndex h d' → F) :
    mlEncode (α • c + β • c') = α • mlEncode c + β • mlEncode c' := by
  have := (mlEncodeₗ F h d').map_add (α • c) (β • c')
  simp only [mlEncodeₗ_apply, map_smul] at this
  simpa [mlEncodeₗ_apply] using this

/-! ### The warm-up `d' = 2`: bilinear forms -/

/-- **The `d' = 2` warm-up**: `𝒞'` maps the coefficients `(c_{i,j})_{i,j∈[h]}`
of a bilinear form in the `x_i`'s and `y_j`'s to the values
`v_{a_1,…,a_h,b_1,…,b_h} = ∑_{i,j ∈ [h]} c_{i,j} · a_i b_j`. -/
theorem mlEncode_bilinear (c : MlIndex h 2 → F) (a : MlAssign F h 2) :
    mlEncode c a = ∑ i : Fin h, ∑ j : Fin h, c ![i, j] * (a 0 i * a 1 j) := by
  classical
  rw [mlEncode, ← Equiv.sum_comp (piFinTwoEquiv (fun _ => Fin h)).symm
      (fun x : MlIndex h 2 => c x * ∏ j, a j (x j)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hx : ((piFinTwoEquiv (fun _ => Fin h)).symm (i, j)) = ![i, j] := by
    funext k; fin_cases k <;> rfl
  rw [hx]
  simp [Fin.prod_univ_two]

/-! ### Base-`h` place value and footnote 7 -/

/-- **The base-`h` digit bijection `[h]^{d'} ≃ Fin (h^{d'})`**, i.e. mathlib's
`finFunctionFinEquiv`. This is the bijection implicit in footnote 7 between
the coefficient index `(i_1, …, i_{d'})` and the exponent `∑_j (i_j − 1) h^{j−1}` (which, with
`[h] = Fin h`, is `∑_j i_j h^{j}`). -/
def digitEquiv (h d' : ℕ) : MlIndex h d' ≃ Fin (h ^ d') := finFunctionFinEquiv

/-- **The base-`h` place value `∑_j i_j h^{j}`** — footnote 7's exponent
`(i_1−1) + (i_2−1)h + ⋯ + (i_{d'}−1)h^{d'−1}`, reindexed to `[h] = Fin h`. -/
def basePlace {h d' : ℕ} (i : MlIndex h d') : ℕ := ∑ j : Fin d', (i j : ℕ) * h ^ (j : ℕ)

theorem basePlace_eq_digitEquiv (i : MlIndex h d') :
    basePlace i = (digitEquiv h d' i : ℕ) :=
  (finFunctionFinEquiv_apply i).symm

theorem basePlace_lt (i : MlIndex h d') : basePlace i < h ^ d' := by
  rw [basePlace_eq_digitEquiv]
  exact (digitEquiv h d' i).isLt

theorem basePlace_injective : Function.Injective (basePlace (h := h) (d' := d')) := by
  intro i i' hii
  rw [basePlace_eq_digitEquiv, basePlace_eq_digitEquiv] at hii
  exact (digitEquiv h d').injective (Fin.ext hii)

@[simp] theorem basePlace_digitEquiv_symm (n : Fin (h ^ d')) :
    basePlace ((digitEquiv h d').symm n) = (n : ℕ) := by
  rw [basePlace_eq_digitEquiv, Equiv.apply_symm_apply]

/-- **Footnote 7's assignment**: `a_i^{(j)} = t^{i · h^{j}}`, i.e. GS's
sequence `(t^0, …, t^{h−1}, t^0, …, t^{(h−1)h}, …, t^0, …, t^{(h−1)h^{d'−1}})`. -/
def powAssign (h d' : ℕ) (t : F) : MlAssign F h d' :=
  fun j i => t ^ ((i : ℕ) * h ^ (j : ℕ))

/-- The monomial identity at the heart of footnote 7:
`∏_j t^{i_j h^{j}} = t^{∑_j i_j h^{j}}`. -/
theorem prod_powAssign (t : F) (i : MlIndex h d') :
    (∏ j : Fin d', powAssign h d' t j (i j)) = t ^ basePlace i := by
  simp only [powAssign, basePlace]
  exact Finset.prod_pow_eq_pow_sum Finset.univ _ t

/-- **Footnote 7**: for a univariate polynomial `q'` of degree
`d = h^{d'} − 1`, written in base-`h` digits as `q'(t) = ∑_{i_1,…,i_{d'}} q'_{i_1,…,i_{d'}}
t^{∑_j i_j h^{j}}`, the value `q'(t)` equals the entry of `𝒞'(q')` associated with the assignment
`a_i^{(j)} = t^{i·h^{j}}`. -/
theorem footnote7 (t : F) (q : MlIndex h d' → F) :
    mlEncode q (powAssign h d' t) = ∑ i : MlIndex h d', q i * t ^ basePlace i := by
  simp only [mlEncode]
  exact Finset.sum_congr rfl fun i _ => by rw [prod_powAssign]

/-! ### The message of the inner code as a univariate polynomial -/

/-- **The univariate polynomial named by an inner-code message**: the
degree-`(h^{d'} − 1)` polynomial `q'` whose coefficient at the base-`h` place `∑_j i_j h^{j}` is
`q'_{i_1,…,i_{d'}}`. -/
def msgUniPoly (q : MlIndex h d' → F) : Polynomial F :=
  ∑ i : MlIndex h d', Polynomial.monomial (basePlace i) (q i)

theorem msgUniPoly_natDegree_le (q : MlIndex h d' → F) :
    (msgUniPoly q).natDegree ≤ h ^ d' - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (basePlace_lt i))

@[simp] theorem msgUniPoly_coeff (q : MlIndex h d' → F) (i : MlIndex h d') :
    (msgUniPoly q).coeff (basePlace i) = q i := by
  classical
  rw [msgUniPoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    have hne' : basePlace i' ≠ basePlace i := fun hEq => hne (basePlace_injective hEq)
    simp [Polynomial.coeff_monomial, hne']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `q'(t)` computed from the coefficient list, matching `footnote7`. -/
theorem msgUniPoly_eval (q : MlIndex h d' → F) (t : F) :
    (msgUniPoly q).eval t = mlEncode q (powAssign h d' t) := by
  rw [footnote7, msgUniPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by simp [Polynomial.eval_monomial]

/-- The coefficient list of a univariate polynomial, read in base-`h` digits. -/
def coeffVec (h d' : ℕ) (p : Polynomial F) : MlIndex h d' → F :=
  fun i => p.coeff (basePlace i)

/-- **Every univariate polynomial of degree `< h^{d'}` is an inner-code message**
("`q'` … is encoded by the inner-code"). -/
theorem msgUniPoly_coeffVec {p : Polynomial F} (hp : p.natDegree < h ^ d') :
    msgUniPoly (coeffVec h d' p) = p := by
  classical
  ext n
  by_cases hn : n < h ^ d'
  · have hi : ((digitEquiv h d').symm ⟨n, hn⟩ : MlIndex h d') = _ := rfl
    have hb : basePlace ((digitEquiv h d').symm ⟨n, hn⟩) = n := by
      rw [basePlace_digitEquiv_symm]
    rw [← hb, msgUniPoly_coeff, coeffVec, hb]
  · have h1 : (msgUniPoly (coeffVec h d' p)).natDegree < n := by
      refine lt_of_le_of_lt (msgUniPoly_natDegree_le _) ?_
      omega
    have h2 : p.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1,
      Polynomial.coeff_eq_zero_of_natDegree_lt h2]

/-- `q'(t)` really is footnote 7's entry of `𝒞'(q')`, for `q'` given as a polynomial. -/
theorem eval_eq_mlEncode_coeffVec {p : Polynomial F} (hp : p.natDegree < h ^ d') (t : F) :
    p.eval t = mlEncode (coeffVec h d' p) (powAssign h d' t) := by
  rw [← msgUniPoly_eval, msgUniPoly_coeffVec hp]

/-! ### Multilinearity in each block, and the linearity checks -/

/-- Replace block `j` of an assignment by `x`, keeping all other blocks. -/
def blockSet (a : MlAssign F h d') (j : Fin d') (x : Fin h → F) : MlAssign F h d' :=
  Function.update a j x

omit [Field F] in
@[simp] theorem blockSet_self (a : MlAssign F h d') (j : Fin d') : blockSet a j (a j) = a :=
  Function.update_eq_self _ _

omit [Field F] in
/-- Replacing the same block twice keeps only the last replacement. -/
theorem blockSet_blockSet (a : MlAssign F h d') (j : Fin d') (x y : Fin h → F) :
    blockSet (blockSet a j x) j y = blockSet a j y := by
  ext k i
  by_cases hkj : k = j
  · subst k
    simp [blockSet]
  · simp [blockSet, hkj]

/-- Factoring a codeword's value through block `j`: the value is `F`-linear in block `j`, with
the coefficient of `x_i` being `∑_{i_{j'} : j' ≠ j} c · ∏_{j' ≠ j} a_{i_{j'}}^{(j')}`. -/
theorem mlEncode_blockSet_eq (c : MlIndex h d' → F) (a : MlAssign F h d') (j : Fin d')
    (x : Fin h → F) :
    mlEncode c (blockSet a j x) =
      ∑ i : MlIndex h d', (c i * ∏ j' ∈ Finset.univ.erase j, a j' (i j')) * x (i j) := by
  classical
  simp only [mlEncode, blockSet]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j' => Function.update a j x j' (i j'))
    (Finset.mem_univ j)]
  have herase : ∀ j' ∈ Finset.univ.erase j,
      Function.update a j x j' (i j') = a j' (i j') := by
    intro j' hj'
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [Finset.prod_congr rfl herase, Function.update_self]
  ring

/-- **A valid codeword is linear in the variables `z_i^{(j)}` of each block `j`**. -/
theorem mlEncode_blockSet_add (c : MlIndex h d' → F) (a : MlAssign F h d') (j : Fin d')
    (x y : Fin h → F) :
    mlEncode c (blockSet a j (x + y))
      = mlEncode c (blockSet a j x) + mlEncode c (blockSet a j y) := by
  simp only [mlEncode_blockSet_eq, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

theorem mlEncode_blockSet_smul (c : MlIndex h d' → F) (a : MlAssign F h d') (j : Fin d')
    (α : F) (x : Fin h → F) :
    mlEncode c (blockSet a j (α • x)) = α * mlEncode c (blockSet a j x) := by
  simp only [mlEncode_blockSet_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Perfect completeness of the `j`-th linearity check**: for a
codeword, `v_{r̄} + v_{r̄ with block j set to s} = v_{t̄}`, where `t̄` is `r̄` with block `j`
replaced by `r^{(j)} + s^{(j)}`. -/
theorem mlEncode_blockLin (c : MlIndex h d' → F) (r : MlAssign F h d') (j : Fin d')
    (s : Fin h → F) :
    mlEncode c r + mlEncode c (blockSet r j s) = mlEncode c (blockSet r j (r j + s)) := by
  rw [mlEncode_blockSet_add, blockSet_self]

/-- GS's literal second query of the `j`-th linearity check: the assignment that is `s` on block
`j` and `0` on every other block. -/
def blockOnly (h d' : ℕ) (j : Fin d') (s : Fin h → F) : MlAssign F h d' :=
  Function.update 0 j s

/-- **The defect in GS §3.3**: for `d' ≥ 2` every codeword vanishes at GS's literal
second query `v_{(0,…,0,s^{(j)},0,…,0)}`, because the monomial `∏_{j'} a_{i_{j'}}^{(j')}` contains
a factor from a zeroed block. Hence the test as literally written is *not* the block-linearity
test; the intended test is `mlEncode_blockLin`, which freezes the other blocks at `r̄`. -/
theorem mlEncode_blockOnly_eq_zero (hd : 1 < d') (c : MlIndex h d' → F) (j : Fin d')
    (s : Fin h → F) : mlEncode c (blockOnly h d' j s) = 0 := by
  classical
  have hjne : ∃ j' : Fin d', j' ≠ j := by
    refine ⟨⟨if (j : ℕ) = 0 then 1 else 0, ?_⟩, ?_⟩
    · split <;> omega
    · intro hEq
      have := congrArg Fin.val hEq
      simp only at this
      split at this <;> omega
  obtain ⟨j', hj'⟩ := hjne
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (∏ k : Fin d', Function.update (0 : MlAssign F h d') j s k (i k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j') (by rw [Function.update_of_ne hj']; rfl)
  simp [blockOnly, this]

/-! ### The inner codeword as a low-degree polynomial -/

/-- The inner codeword `𝒞'(c)`, viewed as a `d'h`-variate polynomial. -/
def mlPoly (c : MlIndex h d' → F) : MvPolynomial (Fin d' × Fin h) F :=
  ∑ i : MlIndex h d', MvPolynomial.C (c i) * ∏ j : Fin d', MvPolynomial.X (j, i j)

/-- **A codeword is a multi-variate polynomial of total degree `d'`** — the property the
total-degree test of GS §3.3 verifies. -/
theorem mlPoly_totalDegree_le (c : MlIndex h d' → F) : (mlPoly c).totalDegree ≤ d' := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (MvPolynomial.C (c i) : MvPolynomial (Fin d' × Fin h) F).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  rw [hC, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ j : Fin d', (MvPolynomial.X (R := F) (j, i j)).totalDegree
      ≤ ∑ _j : Fin d', 1 := Finset.sum_le_sum fun j _ => by
          simp [MvPolynomial.totalDegree_X]
    _ = d' := by simp

theorem mlPoly_eval (c : MlIndex h d' → F) (a : MlAssign F h d') :
    MvPolynomial.eval (fun p : Fin d' × Fin h => a p.1 p.2) (mlPoly c) = mlEncode c a := by
  simp [mlPoly, mlEncode]

/-- The set of functions the total-degree test of GS §3.3 accepts: evaluations of
`d'h`-variate polynomials of total degree at most `d'`. -/
def lowDegFns (F : Type*) [Field F] (h d' : ℕ) : Set (MlAssign F h d' → F) :=
  {w | ∃ p : MvPolynomial (Fin d' × Fin h) F, p.totalDegree ≤ d' ∧
    w = fun a => MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) p}

/-! ### Reed--Muller agreement and unique decoding -/

/-- Distinct total-degree-`≤ d'` polynomials agree on at most a `d'/|F|` fraction of
assignments. The cube here is the assignment domain of the inner code; reindexing through
`Fintype.equivFin` leaves the uniform average over assignments unchanged. -/
theorem lowDeg_agreement_eventProb_le
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ)
    (P Q : MvPolynomial (Fin d' × Fin h) F) (hne : P ≠ Q)
    (hPdeg : P.totalDegree ≤ d') (hQdeg : Q.totalDegree ≤ d') :
    Probability.eventProb (fun a : MlAssign F h d' =>
      MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) P =
        MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) Q) ≤
      (d' : ℝ) / (Fintype.card F : ℝ) := by
  let e : (Fin d' × Fin h) ≃ Fin (Fintype.card (Fin d' × Fin h)) :=
    Fintype.equivFin _
  let efun : ((Fin d' × Fin h) → F) ≃ (Fin (Fintype.card (Fin d' × Fin h)) → F) :=
    e.arrowCongr (Equiv.refl F)
  let ecurry : ((Fin d' × Fin h) → F) ≃ MlAssign F h d' :=
    Equiv.curry (Fin d') (Fin h) F
  have hPdeg' : (MvPolynomial.rename e P).totalDegree ≤ d' :=
    (MvPolynomial.totalDegree_rename_le e P).trans hPdeg
  have hQdeg' : (MvPolynomial.rename e Q).totalDegree ≤ d' :=
    (MvPolynomial.totalDegree_rename_le e Q).trans hQdeg
  have hne' : MvPolynomial.rename e P ≠ MvPolynomial.rename e Q := by
    intro h
    apply hne
    exact (MvPolynomial.rename_injective e e.injective) h
  have hfin := Codes.ReedMuller.distance_eventProb_le hne' hPdeg' hQdeg'
  have hprod :
      Probability.eventProb (fun a : (Fin d' × Fin h) → F =>
        MvPolynomial.eval a P = MvPolynomial.eval a Q) =
        Probability.eventProb (fun x : Fin (Fintype.card (Fin d' × Fin h)) → F =>
          MvPolynomial.eval x (MvPolynomial.rename e P) =
            MvPolynomial.eval x (MvPolynomial.rename e Q)) := by
    apply Probability.eventProb_equiv efun
    intro a
    have ha : efun a ∘ e = a := by
      funext z
      simp [efun, Function.comp_def]
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    rw [ha]
  have hassign :
      Probability.eventProb (fun a : MlAssign F h d' =>
        MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) P =
          MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) Q) =
        Probability.eventProb (fun a : (Fin d' × Fin h) → F =>
          MvPolynomial.eval a P = MvPolynomial.eval a Q) := by
    symm
    apply Probability.eventProb_equiv ecurry
    intro a
    rfl
  rw [hassign, hprod]
  exact hfin

/-- Two degree-`≤ d'` polynomials that are each closer than half the Reed--Muller distance to
the same word are equal. This gives the unique nearby polynomial in the case of GS Lemma 3.2
where the word is close to a low-degree polynomial. -/
theorem lowDeg_unique_of_relativeDistance_lt
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ)
    (P Q : MvPolynomial (Fin d' × Fin h) F)
    (hPdeg : P.totalDegree ≤ d') (hQdeg : Q.totalDegree ≤ d')
    {w : MlAssign F h d' → F}
    (hPw : PCP.RobustLTC.relativeDistance w
        (fun a => MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) P) <
      (1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 2)
    (hQw : PCP.RobustLTC.relativeDistance w
        (fun a => MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) Q) <
      (1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 2) :
    P = Q := by
  by_contra hne
  let evalP : MlAssign F h d' → F :=
    fun a => MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) P
  let evalQ : MlAssign F h d' → F :=
    fun a => MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) Q
  have hagree := lowDeg_agreement_eventProb_le F h d' P Q hne hPdeg hQdeg
  have hcomp := Probability.eventProb_not_eq_one_sub
    (fun a : MlAssign F h d' => evalP a = evalQ a)
  have hdisagree :
      1 - (d' : ℝ) / (Fintype.card F : ℝ) ≤
        Probability.eventProb (fun a : MlAssign F h d' => evalP a ≠ evalQ a) := by
    rw [hcomp]
    linarith
  have hrel :
      Probability.eventProb (fun a : MlAssign F h d' => evalP a ≠ evalQ a) =
        PCP.RobustLTC.relativeDistance evalP evalQ := by
    unfold Probability.eventProb Probability.avg PCP.RobustLTC.relativeDistance
      PCP.RobustLTC.hammingDistance
    have hsum :
        (∑ x : MlAssign F h d', if evalP x ≠ evalQ x then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun x : MlAssign F h d' => evalP x ≠ evalQ x)).card : ℝ) := by
      simpa using
        (Finset.sum_boole (R := ℝ) (fun x : MlAssign F h d' => evalP x ≠ evalQ x)
          (Finset.univ : Finset (MlAssign F h d')))
    have hmain := congrArg (fun z : ℝ => z / (Fintype.card (MlAssign F h d') : ℝ)) hsum
    convert hmain using 1
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hx' : evalP x = evalQ x <;> simp [hx']
  have hlow :
      1 - (d' : ℝ) / (Fintype.card F : ℝ) ≤
        PCP.RobustLTC.relativeDistance evalP evalQ := by
    rw [← hrel]
    exact hdisagree
  have htri := PCP.RobustLTC.relativeDistance_triangle evalP w evalQ
  rw [PCP.RobustLTC.relativeDistance_comm evalP w] at htri
  linarith

/-! In the case of Lemma 3.2 where the word is close to a low-degree polynomial, the proof uses
the minimizing polynomial itself rather than an assumed decoder. -/

/-- The finite low-degree minimum is attained by the evaluation of a polynomial of total
degree at most `d'`. This is the closest polynomial used in the close case of GS Lemma 3.2. -/
theorem exists_lowDeg_poly_relativeDistance_eq
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ)
    (w : MlAssign F h d' → F) :
    ∃ p : MvPolynomial (Fin d' × Fin h) F,
      p.totalDegree ≤ d' ∧
        PCP.RobustLTC.distanceToCode (lowDegFns F h d') w =
          PCP.RobustLTC.relativeDistance w
            (fun a => MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) p) := by
  classical
  let candidates :=
    (Finset.univ : Finset (MlAssign F h d' → F)).filter
      (fun g => g ∈ lowDegFns F h d')
  have hzero : (fun _ : MlAssign F h d' => (0 : F)) ∈ lowDegFns F h d' := by
    refine ⟨0, by simp, ?_⟩
    funext a
    simp
  have hcandidates : candidates.Nonempty := by
    exact ⟨fun _ => 0, by simp [candidates, hzero]⟩
  unfold PCP.RobustLTC.distanceToCode
  dsimp
  rw [dite_eq_left hcandidates]
  obtain ⟨g, hg, hmin⟩ :=
    Finset.exists_mem_eq_inf' hcandidates
      (fun g => PCP.RobustLTC.relativeDistance w g)
  have hgcode : g ∈ lowDegFns F h d' := (Finset.mem_filter.mp hg).2
  rcases hgcode with ⟨p, hp, rfl⟩
  exact ⟨p, hp, hmin⟩

theorem innerCodewords_subset_lowDegFns :
    innerCodewords F h d' ⊆ lowDegFns F h d' := by
  rintro w ⟨c, rfl⟩
  exact ⟨mlPoly c, mlPoly_totalDegree_le c, by funext a; rw [mlPoly_eval]⟩

/-! ### Self-correction by interpolation -/

/-- The restriction of the codeword `𝒞'(c)` to the line `t ↦ a + t·b`, as a univariate
polynomial. Because `𝒞'(c)` has total degree `d'`, this has degree at most `d'`
(`mlLinePoly_natDegree_le`), which is what makes self-correction with `d' + 1` queries possible. -/
def mlLinePoly (c : MlIndex h d' → F) (a b : MlAssign F h d') : Polynomial F :=
  ∑ i : MlIndex h d', Polynomial.C (c i) *
    ∏ j : Fin d', (Polynomial.C (a j (i j)) + Polynomial.C (b j (i j)) * Polynomial.X)

theorem mlLinePoly_natDegree_le (c : MlIndex h d' → F) (a b : MlAssign F h d') :
    (mlLinePoly c a b).natDegree ≤ d' := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ j : Fin d',
        (Polynomial.C (a j (i j)) + Polynomial.C (b j (i j)) * Polynomial.X).natDegree
      ≤ ∑ _j : Fin d', 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp only [Polynomial.natDegree_C, max_le_iff]
        exact ⟨Nat.zero_le _, (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le⟩
    _ = d' := by simp

theorem mlLinePoly_eval (c : MlIndex h d' → F) (a b : MlAssign F h d') (t : F) :
    (mlLinePoly c a b).eval t = mlEncode c (a + t • b) := by
  simp only [mlLinePoly, mlEncode, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by
    refine congrArg _ (Finset.prod_congr rfl fun j _ => by ring)

/-- **Self-correction of an inner-code entry**: the value `𝒞'(c)(a)` is a
fixed linear combination — the Lagrange weights at `0` — of the values of `𝒞'(c)` at the `|s|`
points `a + t·b` of any line through `a`, whenever `|s| > d'`. Since `d' + 1` points suffice,
this is GS's "self-correction … via polynomial interpolation, requiring only `d' + 1` queries". -/
theorem mlEncode_selfCorrect [DecidableEq F] (c : MlIndex h d' → F) (a b : MlAssign F h d')
    {s : Finset F} (hs : d' < s.card) :
    mlEncode c a
      = ∑ t ∈ s, mlEncode c (a + t • b) * (Lagrange.basis s id t).eval 0 := by
  classical
  have hdeg : (mlLinePoly c a b).degree < (s.card : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_le_natDegree) ?_
    exact_mod_cast lt_of_le_of_lt (mlLinePoly_natDegree_le c a b) hs
  have hinj : Set.InjOn (id : F → F) (s : Set F) := fun _ _ _ _ hEq => hEq
  have hint := Lagrange.eq_interpolate (v := (id : F → F)) hinj hdeg
  have h0 : (mlLinePoly c a b).eval 0 = mlEncode c a := by
    rw [mlLinePoly_eval]
    simp
  rw [← h0]
  conv_lhs => rw [hint]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mlLinePoly_eval]
  simp only [id_eq]

theorem lemma32_eventProb_disagree_eq_relativeDistance
    {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (u v : I → A) :
    Probability.eventProb (fun i => u i ≠ v i) =
      PCP.RobustLTC.relativeDistance u v := by
  classical
  unfold Probability.eventProb Probability.avg PCP.RobustLTC.relativeDistance
    PCP.RobustLTC.hammingDistance
  have hsum :
      (∑ x : I, if u x ≠ v x then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun x : I => u x ≠ v x)).card : ℝ) := by
    simpa using
      (Finset.sum_boole (R := ℝ) (fun x : I => u x ≠ v x)
        (Finset.univ : Finset I))
  have hmain := congrArg (fun z : ℝ => z / (Fintype.card I : ℝ)) hsum
  convert hmain using 1
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : u x = v x <;> simp [h]

/-- The interpolation value returned by the paper's random-line self-corrector. -/
def selfCorrectWord {F : Type*} [Field F] [DecidableEq F] {h d' : ℕ}
    (w : MlAssign F h d' → F) (a b : MlAssign F h d') (s : Finset F) : F :=
  ∑ t ∈ s, w (a + t • b) * (Lagrange.basis s id t).eval 0

theorem eventProb_selfCorrectWord_ne_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {h d' : ℕ}
    (w : MlAssign F h d' → F) (c : MlIndex h d' → F)
    (a : MlAssign F h d') (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s) :
    Probability.eventProb (fun b : MlAssign F h d' =>
        selfCorrectWord w a b s ≠ mlEncode c a) ≤
      (s.card : ℝ) * PCP.RobustLTC.relativeDistance w (mlEncode c) := by
  classical
  let E : {t // t ∈ s} → MlAssign F h d' → Prop := fun t b =>
    w (a + (t : F) • b) ≠ mlEncode c (a + (t : F) • b)
  have hcover : ∀ b : MlAssign F h d',
      selfCorrectWord w a b s ≠ mlEncode c a → ∃ t, E t b := by
    intro b hbad
    by_contra hnone
    push Not at hnone
    apply hbad
    rw [mlEncode_selfCorrect c a b hs]
    unfold selfCorrectWord
    apply Finset.sum_congr rfl
    intro t ht
    have heq := hnone ⟨t, ht⟩
    simp only [E, not_not] at heq
    rw [heq]
  have hunion :
      Probability.eventProb (fun b : MlAssign F h d' => ∃ t, E t b) ≤
        ∑ t : {t // t ∈ s}, Probability.eventProb (E t) :=
    Probability.eventProb_exists_le_sum E
  have hterm (t : {t // t ∈ s}) :
      Probability.eventProb (E t) = PCP.RobustLTC.relativeDistance w (mlEncode c) := by
    have ht0 : (t : F) ≠ 0 := by
      intro ht
      apply hs0
      simpa [ht] using t.property
    let e : MlAssign F h d' ≃ MlAssign F h d' :=
      { toFun := fun b => a + (t : F) • b
        invFun := fun y => (t : F)⁻¹ • (y - a)
        left_inv := by
          intro b
          dsimp
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0]
          simp
        right_inv := by
          intro y
          dsimp
          rw [smul_smul, mul_inv_cancel₀ ht0]
          simp }
    calc
      Probability.eventProb (E t) =
          Probability.eventProb (fun x : MlAssign F h d' => w x ≠ mlEncode c x) := by
        apply Probability.eventProb_equiv e
        intro b
        rfl
      _ = PCP.RobustLTC.relativeDistance w (mlEncode c) :=
        lemma32_eventProb_disagree_eq_relativeDistance w (mlEncode c)
  calc
    Probability.eventProb (fun b : MlAssign F h d' =>
        selfCorrectWord w a b s ≠ mlEncode c a) ≤
        Probability.eventProb (fun b : MlAssign F h d' => ∃ t, E t b) :=
      Probability.eventProb_mono hcover
    _ ≤ ∑ t : {t // t ∈ s}, Probability.eventProb (E t) := hunion
    _ = ∑ _t : {t // t ∈ s},
        PCP.RobustLTC.relativeDistance w (mlEncode c) := by
      apply Finset.sum_congr rfl
      intro t _
      exact hterm t
    _ = (s.card : ℝ) * PCP.RobustLTC.relativeDistance w (mlEncode c) := by
      simp

/-- A random self-correction line recovers the outer polynomial value unless one of its
`|s|` queried inner coordinates lies in the block's disagreement set. -/
theorem eventProb_outerValue_selfCorrect_ne_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {h d' d : ℕ}
    (hd : d + 1 = h ^ d') {q : Polynomial F} (hq : q.natDegree ≤ d)
    (w : MlAssign F h d' → F) (t : F) (s : Finset F)
    (hs : d' < s.card) (hs0 : 0 ∉ s) :
    Probability.eventProb (fun b : MlAssign F h d' =>
        selfCorrectWord w (powAssign h d' t) b s ≠ q.eval t) ≤
      (s.card : ℝ) * PCP.RobustLTC.relativeDistance w
        (mlEncode (coeffVec h d' q)) := by
  have hlt : q.natDegree < h ^ d' := by omega
  rw [eval_eq_mlEncode_coeffVec hlt t]
  exact eventProb_selfCorrectWord_ne_le w (coeffVec h d' q)
    (powAssign h d' t) s hs hs0

/-- If an outer equality check should reject, then it can accept after the two independent
self-corrections only when at least one queried inner block is self-corrected incorrectly. -/
theorem eventProb_selfCorrected_outerEquality_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {h d' d : ℕ}
    (hd : d + 1 = h ^ d')
    {q₁ q₂ : Polynomial F} (hq₁ : q₁.natDegree ≤ d) (hq₂ : q₂.natDegree ≤ d)
    (w₁ w₂ : MlAssign F h d' → F) (t₁ t₂ : F) (s : Finset F)
    (hs : d' < s.card) (hs0 : 0 ∉ s) (hne : q₁.eval t₁ ≠ q₂.eval t₂) :
    Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
        selfCorrectWord w₁ (powAssign h d' t₁) b.1 s =
          selfCorrectWord w₂ (powAssign h d' t₂) b.2 s) ≤
      (s.card : ℝ) *
        (PCP.RobustLTC.relativeDistance w₁ (mlEncode (coeffVec h d' q₁)) +
          PCP.RobustLTC.relativeDistance w₂ (mlEncode (coeffVec h d' q₂))) := by
  let bad₁ : MlAssign F h d' → Prop := fun b =>
    selfCorrectWord w₁ (powAssign h d' t₁) b s ≠ q₁.eval t₁
  let bad₂ : MlAssign F h d' → Prop := fun b =>
    selfCorrectWord w₂ (powAssign h d' t₂) b s ≠ q₂.eval t₂
  have hcover : ∀ b : MlAssign F h d' × MlAssign F h d',
      selfCorrectWord w₁ (powAssign h d' t₁) b.1 s =
          selfCorrectWord w₂ (powAssign h d' t₂) b.2 s →
        bad₁ b.1 ∨ bad₂ b.2 := by
    intro b heq
    by_contra hgood
    push Not at hgood
    simp only [bad₁, bad₂, not_not] at hgood
    apply hne
    calc
      q₁.eval t₁ =
          selfCorrectWord w₁ (powAssign h d' t₁) b.1 s := (hgood.1).symm
      _ = selfCorrectWord w₂ (powAssign h d' t₂) b.2 s := heq
      _ = q₂.eval t₂ := hgood.2
  have hmarg₁ :
      Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' => bad₁ b.1) =
        Probability.eventProb bad₁ :=
    PCP.DFKRS.DHK.eventProb_fst bad₁
  have hmarg₂ :
      Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' => bad₂ b.2) =
        Probability.eventProb bad₂ := by
    calc
      Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' => bad₂ b.2) =
          Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' => bad₂ b.1) := by
        apply Probability.eventProb_equiv
          (Equiv.prodComm (MlAssign F h d') (MlAssign F h d'))
        intro b
        rfl
      _ = Probability.eventProb bad₂ := PCP.DFKRS.DHK.eventProb_fst bad₂
  have hbad₁ :
      Probability.eventProb bad₁ ≤
        (s.card : ℝ) *
          PCP.RobustLTC.relativeDistance w₁ (mlEncode (coeffVec h d' q₁)) :=
    eventProb_outerValue_selfCorrect_ne_le hd hq₁ w₁ t₁ s hs hs0
  have hbad₂ :
      Probability.eventProb bad₂ ≤
        (s.card : ℝ) *
          PCP.RobustLTC.relativeDistance w₂ (mlEncode (coeffVec h d' q₂)) :=
    eventProb_outerValue_selfCorrect_ne_le hd hq₂ w₂ t₂ s hs hs0
  calc
    Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
        selfCorrectWord w₁ (powAssign h d' t₁) b.1 s =
          selfCorrectWord w₂ (powAssign h d' t₂) b.2 s) ≤
        Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
          bad₁ b.1 ∨ bad₂ b.2) :=
      Probability.eventProb_mono hcover
    _ ≤ Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' => bad₁ b.1) +
          Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' => bad₂ b.2) :=
      Probability.eventProb_or_le _ _
    _ = Probability.eventProb bad₁ + Probability.eventProb bad₂ := by rw [hmarg₁, hmarg₂]
    _ ≤ (s.card : ℝ) *
          PCP.RobustLTC.relativeDistance w₁ (mlEncode (coeffVec h d' q₁)) +
        (s.card : ℝ) *
          PCP.RobustLTC.relativeDistance w₂ (mlEncode (coeffVec h d' q₂)) :=
      add_le_add hbad₁ hbad₂
    _ = (s.card : ℝ) *
        (PCP.RobustLTC.relativeDistance w₁ (mlEncode (coeffVec h d' q₁)) +
          PCP.RobustLTC.relativeDistance w₂ (mlEncode (coeffVec h d' q₂))) := by
      ring


/-! ### The codeword test for the inner code -/

/-- **The query count of the inner-code test**: `d'` linearity checks of `3`
queries each, plus a total-degree test using `d' + 2` queries. -/
def innerQueryCount (d' : ℕ) : ℕ := 3 * d' + d' + 2

/-- The randomness of one linearity check: a block index `j`, a full random
assignment `r̄`, and a random block value `s^{(j)}`.

Choosing `j` uniformly is the "alternatively, we may perform one of these linear tests, selected
at random (with equal probability)" variant of GS §3.3. -/
abbrev InnerLinRand (F : Type*) (h d' : ℕ) : Type _ :=
  Fin d' × MlAssign F h d' × (Fin h → F)

/-- **The `j`-th linearity check** (corrected as described in the module
docstring): `w(r̄) + w(r̄ with block j replaced by s) = w(t̄)`, where `t̄` is `r̄` with block `j`
replaced by `r^{(j)} + s`. -/
def blockLinAccepts (w : MlAssign F h d' → F) (R : InnerLinRand F h d') : Prop :=
  w R.2.1 + w (blockSet R.2.1 R.1 R.2.2) = w (blockSet R.2.1 R.1 (R.2.1 R.1 + R.2.2))

variable [Fintype F] [DecidableEq F]

/-- The rejection probability of the linearity part of the inner-code test, with the block index
chosen uniformly. -/
def innerRejProb (w : MlAssign F h d' → F) : ℝ :=
  Probability.eventProb fun R : InnerLinRand F h d' => ¬ blockLinAccepts w R

/-- The residual word on block `j` after the other blocks of `r` have been frozen.  This is the
paper's `w'_{j,r̄}` in the proof of GS Lemma 3.2. -/
def blockResidual (w : MlAssign F h d' → F) (j : Fin d') (r : MlAssign F h d') :
    (Fin h → F) → F :=
  fun s => w (blockSet r j s)

/-- The BLR rejection probability of one frozen-block residual. -/
def blockResidualRejProb (w : MlAssign F h d' → F) (j : Fin d') (r : MlAssign F h d') : ℝ :=
  Probability.eventProb fun p : (Fin h → F) × (Fin h → F) =>
    ¬ (blockResidual w j r p.1 + blockResidual w j r p.2 =
      blockResidual w j r (p.1 + p.2))

/-- The `{0,1}` indicator of BLR rejection for the residual of block `j` frozen at `z.1`, on the
pair `(z.2.1, z.2.2)`. -/
def blockResidualIndicator (w : MlAssign F h d' → F) (j : Fin d')
    (z : MlAssign F h d' × (Fin h → F) × (Fin h → F)) : ℝ :=
  if ¬ (blockResidual w j z.1 z.2.1 + blockResidual w j z.1 z.2.2 =
      blockResidual w j z.1 (z.2.1 + z.2.2)) then 1 else 0

/-- The reparametrization `((a, s), t) ↦ (a with block j set to t, a j, s)` of the randomness
of one block-linearity check, used to identify it with a BLR check on a frozen residual. -/
def blockResidualSwap (j : Fin d') :
    ((MlAssign F h d' × (Fin h → F)) × (Fin h → F)) ≃
      MlAssign F h d' × (Fin h → F) × (Fin h → F) :=
  { toFun := fun z => (blockSet z.1.1 j z.2, z.1.1 j, z.1.2)
    invFun := fun z => ((blockSet z.1 j z.2.1, z.2.2), z.1 j)
    left_inv := by
      intro z
      rcases z with ⟨⟨a, s⟩, t⟩
      simp [blockSet, blockSet_blockSet]
    right_inv := by
      intro z
      rcases z with ⟨a, x, y⟩
      simp [blockSet, blockSet_blockSet] }

omit [Fintype F] [DecidableEq F] in
/-- The block-linearity test is exactly the BLR test on the residual, with the first BLR point
fixed to the frozen assignment's `j`-th block. -/
theorem blockLinAccepts_iff_blockResidual_accepts
    (w : MlAssign F h d' → F) (j : Fin d') (r : MlAssign F h d') (s : Fin h → F) :
    ¬ blockLinAccepts w (j, r, s) ↔
      ¬ (blockResidual w j r (r j) + blockResidual w j r s =
        blockResidual w j r (r j + s)) := by
  simp only [blockLinAccepts, blockResidual]
  rw [blockSet_self]

/-- The rejection probability of the linearity test is the average of the BLR rejection
probabilities of the frozen-block residuals. This is the form to which BLR soundness is
applied. -/
theorem innerRejProb_eq_avg_blockResidualRejProb
    (w : MlAssign F h d' → F) :
    innerRejProb w = Probability.avg (fun j : Fin d' =>
      Probability.avg (fun r : MlAssign F h d' => blockResidualRejProb w j r)) := by
  classical
  let V := (Fin h → F)
  let A := MlAssign F h d'
  letI : Nonempty V := ⟨0⟩
  have hfixed (j : Fin d') :
      Probability.avg (fun z : A × V =>
          if ¬ blockLinAccepts w (j, z.1, z.2) then 1 else 0) =
        Probability.avg (fun z : A × V =>
          if ¬ (blockResidual w j z.1 (z.1 j) +
              blockResidual w j z.1 z.2 =
              blockResidual w j z.1 (z.1 j + z.2)) then 1 else 0) := by
    apply congrArg Probability.avg
    funext z
    simp only [blockLinAccepts_iff_blockResidual_accepts]
  have hswap (j : Fin d') :
      Probability.avg (fun z : (A × V) × V =>
          if ¬ (blockResidual w j z.1.1 (z.1.1 j) +
              blockResidual w j z.1.1 z.1.2 =
              blockResidual w j z.1.1 ((z.1.1 j) + z.1.2)) then 1 else 0) =
        Probability.avg (fun z : A × V × V => blockResidualIndicator w j z) := by
    calc
      _ = Probability.avg (fun z : (A × V) × V =>
          blockResidualIndicator w j (blockResidualSwap j z)) := by
        apply congrArg Probability.avg
        funext z
        simp [blockResidualIndicator, blockResidual, blockSet,
          blockResidualSwap, blockSet_blockSet]
      _ = Probability.avg (fun z : A × V × V => blockResidualIndicator w j z) :=
        Probability.avg_equiv (blockResidualSwap j) (blockResidualIndicator w j)
  unfold innerRejProb blockResidualRejProb Probability.eventProb
  rw [PCP.RobustLTC.avg_prod_eq_avg_right]
  apply congrArg Probability.avg
  funext j
  have hcalc :
      Probability.avg (fun z : A × V =>
          if ¬ blockLinAccepts w (j, z.1, z.2) then 1 else 0) =
        Probability.avg (fun r : A => Probability.avg (fun p : V × V =>
          if ¬ (blockResidual w j r p.1 + blockResidual w j r p.2 =
              blockResidual w j r (p.1 + p.2)) then 1 else 0)) := by
    calc
      Probability.avg (fun z : A × V =>
          if ¬ blockLinAccepts w (j, z.1, z.2) then 1 else 0) =
        Probability.avg (fun z : A × V =>
          if ¬ (blockResidual w j z.1 (z.1 j) +
              blockResidual w j z.1 z.2 =
              blockResidual w j z.1 (z.1 j + z.2)) then 1 else 0) := by
          exact hfixed j
      _ = Probability.avg (fun z : (A × V) × V =>
        if ¬ (blockResidual w j z.1.1 (z.1.1 j) +
            blockResidual w j z.1.1 z.1.2 =
            blockResidual w j z.1.1 ((z.1.1 j) + z.1.2)) then 1 else 0) := by
          exact (Probability.avg_product_right_const _).symm
      _ = Probability.avg (fun z : A × V × V => blockResidualIndicator w j z) := hswap j
      _ = Probability.avg (fun r : A => Probability.avg (fun p : V × V =>
            if ¬ (blockResidual w j r p.1 + blockResidual w j r p.2 =
                blockResidual w j r (p.1 + p.2)) then 1 else 0)) := by
          rw [PCP.RobustLTC.avg_prod_eq_avg_right]
          simp [blockResidualIndicator]
  convert hcalc using 1
  · apply congrArg Probability.avg
    funext z
    rcases z with ⟨a, s⟩
    simp
  · apply congrArg Probability.avg
    funext r
    apply congrArg Probability.avg
    funext p
    simp

omit [Fintype F] [DecidableEq F] in
/-- Perfect completeness of the linearity part: a codeword is accepted on every random string. -/
theorem blockLinAccepts_mlEncode (c : MlIndex h d' → F) (R : InnerLinRand F h d') :
    blockLinAccepts (mlEncode c) R :=
  mlEncode_blockLin c R.2.1 R.1 R.2.2

omit [DecidableEq F] in
@[simp] theorem innerRejProb_mlEncode (c : MlIndex h d' → F) :
    innerRejProb (mlEncode c) = 0 := by
  unfold innerRejProb
  have : (fun R : InnerLinRand F h d' => ¬ blockLinAccepts (mlEncode c) R)
      = fun _ => False := by
    funext R
    simp [blockLinAccepts_mlEncode c R]
  rw [this]
  simp [Probability.eventProb, Probability.avg]

/-! ### The inner code as a `Code`, and the linearity checks as a `LinearCodewordTester` -/

/-- `k' = h^{d'}`. -/
theorem card_mlIndex (h d' : ℕ) : Fintype.card (MlIndex h d') = h ^ d' := by
  simp

/-- `n' = |F|^{d'h}`. -/
theorem card_mlAssign (F : Type*) [Fintype F] (h d' : ℕ) :
    Fintype.card (MlAssign F h d') = Fintype.card F ^ (d' * h) := by
  simp only [MlAssign, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm]

/-- The coordinates of `𝒞'`, indexed by `Fin n'`. -/
def assignIdx (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ) :
    MlAssign F h d' ≃ Fin (Fintype.card (MlAssign F h d')) :=
  Fintype.equivFin _

/-- **The inner code as a `Code F (h^{d'}) (|F|^{d'h})`**. -/
def innerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ) :
    Code F (h ^ d') (Fintype.card (MlAssign F h d')) where
  encode c := fun x =>
    mlEncode (fun i => c (digitEquiv h d' i)) ((assignIdx F h d').symm x)

/-- The distance to the `Code` representation equals the distance to the assignment-indexed
codeword set used by the block residual argument. This is the coordinate reindexing used in the
soundness proof of Lemma 3.2. -/
theorem lemma32_innerCodewords_reindex
    (w : Fin (Fintype.card (MlAssign F h d')) → F) :
    PCP.RobustLTC.distanceToCode (innerCode F h d').codewords w =
      PCP.RobustLTC.distanceToCode (innerCodewords F h d')
        (fun a : MlAssign F h d' => w (assignIdx F h d' a)) := by
  let e : Fin (Fintype.card (MlAssign F h d')) ≃ MlAssign F h d' :=
    (assignIdx F h d').symm
  have hC : (innerCodewords F h d').Nonempty := by
    refine ⟨mlEncode (fun _ => 0), ?_⟩
    exact ⟨fun _ => 0, rfl⟩
  have hdist := PCP.RobustLTC.MProduct.distanceToCode_reindex_eq
    e (innerCodewords F h d') hC w
  have hset :
      {y : Fin (Fintype.card (MlAssign F h d')) → F |
        PCP.RobustLTC.MProduct.reindexWord e y ∈ innerCodewords F h d'} =
        (innerCode F h d').codewords := by
    ext y
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨fun i => q ((digitEquiv h d').symm i), ?_⟩
      funext x
      have hx := congrFun hq ((assignIdx F h d').symm x)
      simpa [e, PCP.RobustLTC.MProduct.reindexWord, innerCode] using hx
    · rintro ⟨c, rfl⟩
      refine ⟨fun i => c (digitEquiv h d' i), ?_⟩
      funext a
      simp [e, PCP.RobustLTC.MProduct.reindexWord, innerCode]
  rw [hset] at hdist
  have he : PCP.RobustLTC.MProduct.reindexWord e w =
      (fun a : MlAssign F h d' => w (assignIdx F h d' a)) := by
    funext a
    rfl
  rw [he] at hdist
  exact hdist

/-- **`F`-linearity of the inner code**, in the `IsLinearCode` form. -/
theorem innerCode_isLinearCode : IsLinearCode (innerCode F h d') := by
  intro α β p q
  funext x
  have hc : (fun i => α * p (digitEquiv h d' i) + β * q (digitEquiv h d' i))
      = α • (fun i => p (digitEquiv h d' i)) + β • (fun i => q (digitEquiv h d' i)) := by
    funext i; simp
  simp only [innerCode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc, mlEncode_linear]
  simp

/-- The inner codeword `𝒞'(c)` as a word over the alphabet `Σ = F^1`, the form a
`LinearCodewordTester` uses. -/
def mlWord (w : MlAssign F h d' → F) :
    Fin (Fintype.card (MlAssign F h d')) → Sym F 1 :=
  fun x _ => w ((assignIdx F h d').symm x)

/-- The codewords of `𝒞'` in `LinearCodewordTester` shape. -/
def mlWordCodewords (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ) :
    Set (Fin (Fintype.card (MlAssign F h d')) → Sym F 1) :=
  {W | ∃ c : MlIndex h d' → F, W = mlWord (mlEncode c)}

/-- The single homogeneous `F`-linear condition `v₁ + v₂ − v₃ = 0` checked by one linearity check.
-/
def innerLinRow (i : Fin (3 * 1)) : F :=
  if (finProdFinEquiv.symm i).1 = 2 then -1 else 1

/-- **The linearity part of the inner-code test as a `LinearCodewordTester`**
("the codeword test is a conjunction of `O(d')` linear tests … alternatively,
we may perform one of these linear tests, selected at random"): each check reads three
coordinates and imposes the single homogeneous condition `v₁ + v₂ = v₃`. The block index `j` is
part of the randomness, which is exactly the "one test selected uniformly" variant. -/
def innerLinTester (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ) :
    LinearCodewordTester F (Fintype.card (MlAssign F h d')) 1 3 (InnerLinRand F h d') where
  query R := ![assignIdx F h d' R.2.1,
    assignIdx F h d' (blockSet R.2.1 R.1 R.2.2),
    assignIdx F h d' (blockSet R.2.1 R.1 (R.2.1 R.1 + R.2.2))]
  cond _ := ⟨Matrix.of fun row i => if row = 0 then innerLinRow i else 0⟩

/-- **Perfect completeness of the linearity checks**. -/
theorem innerLinTester_perfectCompleteness
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ) :
    (innerLinTester F h d').PerfectCompleteness (mlWordCodewords F h d') := by
  rintro W ⟨c, rfl⟩ R
  show (Matrix.of fun row i => if row = 0 then innerLinRow i else 0).mulVec _ = 0
  funext row
  by_cases hrow : row = 0
  · subst hrow
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 1))]
    simp only [innerLinRow, innerLinTester, LinearCodewordTester.view, mlWord,
      Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.isValue]
    have hlin := mlEncode_blockLin c R.2.1 R.1 R.2.2
    simp only [Fin.reduceEq, reduceIte, one_mul]
    linear_combination hlin
  · simp [Matrix.mulVec, dotProduct, hrow]

/-! ### The multilinear structure step of Lemma 3.2

A low-degree polynomial whose block residuals are all additive is an inner codeword. -/

/-- The substitution that sets every variable of block `j` to `0` and fixes all others. -/
def blockZeroSubst (j : Fin d') : (Fin d' × Fin h) →
    MvPolynomial (Fin d' × Fin h) F :=
  fun x => if x.1 = j then 0 else MvPolynomial.X x

/-- The polynomial `p` with every variable of block `j` set to `0`. -/
def blockZeroPoly (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d') :
    MvPolynomial (Fin d' × Fin h) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (blockZeroSubst j) p

theorem blockZeroPoly_coeff_of_avoiding
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (s : (Fin d' × Fin h) →₀ ℕ)
    (hs : ∀ x ∈ s.support, x.1 ≠ j) :
    (blockZeroPoly p j).coeff s = p.coeff s := by
  classical
  unfold blockZeroPoly
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single s]
  · rw [MvPolynomial.eval₂Hom_monomial]
    simp only [blockZeroSubst]
    rw [Finsupp.prod]
    have hprod : ∀ x ∈ s.support, (if x.1 = j
        then (0 : MvPolynomial (Fin d' × Fin h) F) else MvPolynomial.X x) ^ s x =
        MvPolynomial.X x ^ s x := by
      intro x hx
      simp [hs x hx]
    rw [Finset.prod_congr rfl hprod]
    rw [MvPolynomial.prod_X_pow_eq_monomial]
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    simp
  · intro t ht hts
    by_cases hzero : ∃ x ∈ t.support, x.1 = j
    · obtain ⟨x, hx, hxj⟩ := hzero
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
      have hfactor :
          (if x.1 = j then (0 : MvPolynomial (Fin d' × Fin h) F)
            else MvPolynomial.X x) ^ t x = 0 := by
        simp [blockZeroSubst, hxj, Finsupp.mem_support_iff.mp hx]
      rw [Finset.prod_eq_zero hx hfactor]
      simp
    · have htavoid : ∀ x ∈ t.support, x.1 ≠ j := by
        intro x hx hxj
        exact hzero ⟨x, hx, hxj⟩
      have hne : t ≠ s := hts
      rw [MvPolynomial.eval₂Hom_monomial]
      simp only [blockZeroSubst]
      rw [Finsupp.prod]
      have hprod : ∀ x ∈ t.support,
          (if x.1 = j then (0 : MvPolynomial (Fin d' × Fin h) F)
            else MvPolynomial.X x) ^ t x = MvPolynomial.X x ^ t x := by
        intro x hx
        simp [htavoid x hx]
      rw [Finset.prod_congr rfl hprod]
      rw [MvPolynomial.prod_X_pow_eq_monomial]
      simp [MvPolynomial.coeff_monomial, hne, hne.symm]
  · intro hsnot
    rw [MvPolynomial.eval₂Hom_monomial]
    simp [MvPolynomial.notMem_support_iff.mp hsnot]

theorem blockZeroPoly_totalDegree_le
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (hp : p.totalDegree ≤ d') :
    (blockZeroPoly p j).totalDegree ≤ d' := by
  classical
  unfold blockZeroPoly
  rw [p.as_sum]
  simp only [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  by_cases hzero : ∃ x ∈ s.support, x.1 = j
  · obtain ⟨x, hx, hxj⟩ := hzero
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
    have hfactor :
        (if x.1 = j then (0 : MvPolynomial (Fin d' × Fin h) F)
          else MvPolynomial.X x) ^ s x = 0 := by
      simp [blockZeroSubst, hxj, Finsupp.mem_support_iff.mp hx]
    rw [Finset.prod_eq_zero hx hfactor]
    simp
  · rw [MvPolynomial.eval₂Hom_monomial]
    simp only [blockZeroSubst]
    rw [Finsupp.prod]
    have hprod : ∀ x ∈ s.support,
        (if x.1 = j then (0 : MvPolynomial (Fin d' × Fin h) F)
          else MvPolynomial.X x) ^ s x = MvPolynomial.X x ^ s x := by
      intro x hx
      simp [show x.1 ≠ j from by
        intro hxj
        exact hzero ⟨x, hx, hxj⟩]
    rw [Finset.prod_congr rfl hprod]
    calc
      (MvPolynomial.C (p.coeff s) * ∏ a ∈ s.support, MvPolynomial.X a ^ s a).totalDegree =
          (MvPolynomial.monomial s (p.coeff s)).totalDegree := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
      _ ≤ s.sum (fun _ e => e) := MvPolynomial.totalDegree_monomial_le _ _
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
      _ ≤ d' := hp

theorem blockZeroPoly_eval
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (a : MlAssign F h d') :
    MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2)
        (blockZeroPoly p j) =
      MvPolynomial.eval (fun x : Fin d' × Fin h => (blockSet a j 0) x.1 x.2) p := by
  unfold blockZeroPoly
  change MvPolynomial.eval₂ (RingHom.id F) (fun x : Fin d' × Fin h => a x.1 x.2)
      (MvPolynomial.eval₂ MvPolynomial.C (blockZeroSubst j) p) =
    MvPolynomial.eval₂ (RingHom.id F)
      (fun x : Fin d' × Fin h => (blockSet a j 0) x.1 x.2) p
  rw [← MvPolynomial.eval₂_assoc]
  congr 1
  funext x
  by_cases hx : x.1 = j
  · simp [blockZeroSubst, blockSet, hx]
  · simp [blockZeroSubst, blockSet, hx]

theorem blockZeroPoly_eq_zero_of_eval_eq_zero
    (hfield : d' < Fintype.card F)
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (hp : p.totalDegree ≤ d')
    (hz : ∀ a : MlAssign F h d',
      MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2)
        (blockZeroPoly p j) = 0) :
    blockZeroPoly p j = 0 := by
  let w : MlAssign F h d' → F := fun _ => 0
  have heval :
      (fun a : MlAssign F h d' =>
        MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2)
          (blockZeroPoly p j)) = w := by
    funext a
    simp [w, hz a]
  have hPdist : PCP.RobustLTC.relativeDistance w
      (fun a : MlAssign F h d' =>
        MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2)
          (blockZeroPoly p j)) = 0 := by
    rw [heval]
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
    simp
  have hzerodist : PCP.RobustLTC.relativeDistance w
      (fun a : MlAssign F h d' =>
        MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2)
          (0 : MvPolynomial (Fin d' × Fin h) F)) = 0 := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
    simp [w]
  have hcard : (d' : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast hfield
  have hcardPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hratio : (d' : ℝ) / (Fintype.card F : ℝ) < 1 := by
    apply (div_lt_iff₀ hcardPos).2
    simpa using hcard
  have hthreshold : 0 < (1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 2 := by
    linarith
  exact lowDeg_unique_of_relativeDistance_lt F h d'
    (blockZeroPoly p j) 0
    (blockZeroPoly_totalDegree_le p j hp) (by simp)
    (by rw [hPdist]; exact hthreshold)
    (by rw [hzerodist]; exact hthreshold)

theorem finsupp_totalDegree_reindex
    (s : (Fin d' × Fin h) →₀ ℕ) :
    s.sum (fun _ e => e) = ∑ j : Fin d', ∑ i : Fin h, s (j, i) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Fintype.sum_prod_type _

/-- The total degree of the monomial `s` in the variables of block `j`. -/
def blockWeight (s : (Fin d' × Fin h) →₀ ℕ) (j : Fin d') : ℕ :=
  ∑ i : Fin h, s (j, i)

theorem blockWeight_pos
    (s : (Fin d' × Fin h) →₀ ℕ)
    (hhit : ∀ j : Fin d', ∃ x ∈ s.support, x.1 = j)
    (j : Fin d') :
    0 < blockWeight s j := by
  obtain ⟨x, hx, hxj⟩ := hhit j
  have hxi : x = (j, x.2) := by
    cases x with
    | mk x₁ x₂ => simp_all
  have hne : s (j, x.2) ≠ 0 := by
    rw [← hxi]
    exact Finsupp.mem_support_iff.mp hx
  have hle : s (j, x.2) ≤ ∑ i : Fin h, s (j, i) := by
    exact Finset.single_le_sum (s := (Finset.univ : Finset (Fin h)))
      (f := fun i : Fin h => s (j, i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  simpa [blockWeight] using
    (lt_of_lt_of_le (Nat.pos_of_ne_zero hne) hle)

theorem blockWeight_eq_one
    (s : (Fin d' × Fin h) →₀ ℕ)
    (hsum : s.sum (fun _ e => e) ≤ d')
    (hhit : ∀ j : Fin d', ∃ x ∈ s.support, x.1 = j) :
    ∀ j : Fin d', blockWeight s j = 1 := by
  have hsum_le : (∑ j : Fin d', blockWeight s j) ≤ d' := by
    change (∑ j : Fin d', ∑ i : Fin h, s (j, i)) ≤ d'
    rw [← finsupp_totalDegree_reindex s]
    exact hsum
  have hsum_ge : d' ≤ ∑ j : Fin d', blockWeight s j := by
    calc
      d' = ∑ j : Fin d', 1 := by simp
      _ ≤ ∑ j : Fin d', blockWeight s j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjpos := blockWeight_pos s hhit j
        omega
  have hsum_eq : (∑ j : Fin d', blockWeight s j) = d' :=
    Nat.le_antisymm hsum_le hsum_ge
  have hdecomp :
      (∑ j : Fin d', blockWeight s j) =
        (∑ j : Fin d', (blockWeight s j - 1)) + d' := by
    calc
      (∑ j : Fin d', blockWeight s j) =
          ∑ j : Fin d', ((blockWeight s j - 1) + 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjpos := blockWeight_pos s hhit j
        omega
      _ = (∑ j : Fin d', (blockWeight s j - 1)) +
          ∑ j : Fin d', 1 := by
        rw [Finset.sum_add_distrib]
      _ = (∑ j : Fin d', (blockWeight s j - 1)) + d' := by simp
  have hdiff : ∑ j : Fin d', (blockWeight s j - 1) = 0 := by
    rw [hsum_eq] at hdecomp
    omega
  intro j
  have hle : blockWeight s j - 1 ≤
      ∑ k : Fin d', (blockWeight s k - 1) := by
    exact Finset.single_le_sum (s := (Finset.univ : Finset (Fin d')))
      (f := fun k : Fin d' => blockWeight s k - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hz : blockWeight s j - 1 = 0 := by
    rw [hdiff] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hjpos := blockWeight_pos s hhit j
  omega

theorem blockSupport_single
    (s : (Fin d' × Fin h) →₀ ℕ)
    (hsum : s.sum (fun _ e => e) ≤ d')
    (hhit : ∀ j : Fin d', ∃ x ∈ s.support, x.1 = j) :
    ∀ j : Fin d', ∃ i : Fin h, ∀ k : Fin h,
      s (j, k) = if k = i then 1 else 0 := by
  intro j
  let t : Fin h →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun k : Fin h => s (j, k))
  have htsum : t.sum (fun _ e => e) = 1 := by
    rw [Finsupp.equivFunOnFinite_symm_sum]
    exact blockWeight_eq_one s hsum hhit j
  obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff t).mp htsum
  refine ⟨i, ?_⟩
  intro k
  have hk : t k = (Finsupp.single i 1) k := by
    rw [hi]
  simpa [t, Finsupp.single_apply, eq_comm] using hk

/-- The exponent of the multilinear monomial `∏_j z_{i j}^{(j)}` with one variable from each
block. -/
def blockExponent (i : Fin d' → Fin h) : (Fin d' × Fin h) →₀ ℕ :=
  ∑ j : Fin d', Finsupp.single (j, i j) 1

theorem blockExponent_apply
    (i : Fin d' → Fin h) (j : Fin d') (k : Fin h) :
    blockExponent i (j, k) = if k = i j then 1 else 0 := by
  classical
  unfold blockExponent
  rw [Finset.sum_apply']
  rw [Finset.sum_eq_single j]
  · simp [Finsupp.single_apply, eq_comm]
  · intro x hx hne
    have hpair : (x, i x) ≠ (j, k) := by
      intro hpair
      apply hne
      exact congrArg Prod.fst hpair
    simp [Finsupp.single_apply, hpair]
  · intro hnotmem
    exact (hnotmem (Finset.mem_univ j)).elim

theorem blockSupport_eq_blockExponent
    (s : (Fin d' × Fin h) →₀ ℕ)
    (hsum : s.sum (fun _ e => e) ≤ d')
    (hhit : ∀ j : Fin d', ∃ x ∈ s.support, x.1 = j) :
    ∃ i : Fin d' → Fin h, s = blockExponent i := by
  classical
  have hsingle := blockSupport_single s hsum hhit
  let i : Fin d' → Fin h := fun j => Classical.choose (hsingle j)
  have hi : ∀ (j : Fin d') (k : Fin h),
      s (j, k) = if k = i j then 1 else 0 := by
    intro j k
    exact Classical.choose_spec (hsingle j) k
  refine ⟨i, ?_⟩
  ext x
  rcases x with ⟨j, k⟩
  rw [blockExponent_apply]
  exact hi j k

theorem blockExponent_support
    (i : Fin d' → Fin h) :
    (blockExponent i).support =
      Finset.univ.image (fun j : Fin d' => (j, i j)) := by
  classical
  ext x
  rcases x with ⟨j, k⟩
  simp [Finsupp.mem_support_iff, blockExponent_apply, eq_comm]

theorem blockProduct_eq_monomial
    (i : Fin d' → Fin h) :
    (∏ j : Fin d', MvPolynomial.X (R := F) (j, i j)) =
      MvPolynomial.monomial (blockExponent i) (1 : F) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [blockExponent_support]
  have hinj : Set.InjOn (fun j : Fin d' => (j, i j))
      (↑(Finset.univ : Finset (Fin d')) : Set (Fin d')) := by
    intro j hj k hk h
    exact congrArg Prod.fst h
  rw [Finset.prod_image hinj]
  simp [blockExponent_apply]

theorem mlPoly_as_monomial_sum
    (c : MlIndex h d' → F) :
    mlPoly c = ∑ i : MlIndex h d', MvPolynomial.monomial (blockExponent i) (c i) := by
  unfold mlPoly
  apply Finset.sum_congr rfl
  intro i hi
  rw [blockProduct_eq_monomial (F := F) (h := h) (d' := d') i,
    MvPolynomial.C_mul_monomial]
  simp

theorem blockExponent_injective :
    Function.Injective (blockExponent (h := h) (d' := d')) := by
  intro i i' hi
  funext j
  have happly := congrArg (fun s : (Fin d' × Fin h) →₀ ℕ => s (j, i j)) hi
  rw [blockExponent_apply, blockExponent_apply] at happly
  by_cases hji : i j = i' j
  · exact hji
  · simp [hji] at happly

theorem poly_support_hits_all_blocks
    (p : MvPolynomial (Fin d' × Fin h) F)
    (hzero : ∀ j : Fin d', blockZeroPoly p j = 0) :
    ∀ s ∈ p.support, ∀ j : Fin d', ∃ x ∈ s.support, x.1 = j := by
  intro s hs j
  by_contra hno
  have hsavoid : ∀ x ∈ s.support, x.1 ≠ j := by
    intro x hx hxj
    exact hno ⟨x, hx, hxj⟩
  have hcoeff := blockZeroPoly_coeff_of_avoiding p j s hsavoid
  have hne : p.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hzcoeff : (blockZeroPoly p j).coeff s = 0 := by
    rw [hzero j]
    simp
  apply hne
  calc
    p.coeff s = (blockZeroPoly p j).coeff s := hcoeff.symm
    _ = 0 := hzcoeff

theorem poly_support_canonical
    (p : MvPolynomial (Fin d' × Fin h) F)
    (hp : p.totalDegree ≤ d')
    (hzero : ∀ j : Fin d', blockZeroPoly p j = 0) :
    ∀ s ∈ p.support, ∃ i : MlIndex h d', s = blockExponent i := by
  intro s hs
  apply blockSupport_eq_blockExponent s
  · exact (MvPolynomial.le_totalDegree hs).trans hp
  · exact poly_support_hits_all_blocks p hzero s hs

theorem mlPoly_coeff
    (c : MlIndex h d' → F) (s : (Fin d' × Fin h) →₀ ℕ) :
    (mlPoly c).coeff s =
      ∑ i : MlIndex h d', if blockExponent i = s then c i else 0 := by
  rw [mlPoly_as_monomial_sum]
  rw [MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_monomial, eq_comm]

theorem poly_eq_mlPoly_of_blockZeroPoly_eq_zero
    (p : MvPolynomial (Fin d' × Fin h) F)
    (hp : p.totalDegree ≤ d')
    (hzero : ∀ j : Fin d', blockZeroPoly p j = 0) :
    ∃ c : MlIndex h d' → F, p = mlPoly c := by
  classical
  let c : MlIndex h d' → F :=
    fun i => p.coeff (blockExponent i)
  have hcoeff : ∀ s : (Fin d' × Fin h) →₀ ℕ,
      p.coeff s = (mlPoly c).coeff s := by
    intro s
    rw [mlPoly_coeff]
    by_cases hs : s ∈ p.support
    · obtain ⟨i, hi⟩ := poly_support_canonical p hp hzero s hs
      have hsum :
          (∑ i' : MlIndex h d',
            if blockExponent i' = s then c i' else 0) = c i := by
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro i' hi' hne
          have hnot : blockExponent i' ≠ s := by
            intro he
            apply hne
            exact blockExponent_injective (h := h) (d' := d') (he.trans hi)
          simp [hnot]
        · intro hnot
          exact (hnot (Finset.mem_univ i)).elim
      calc
        p.coeff s = c i := by simp [c, hi]
        _ = ∑ i' : MlIndex h d',
            if blockExponent i' = s then c i' else 0 := hsum.symm
    · have hsumzero :
          (∑ i : MlIndex h d',
            if blockExponent i = s then c i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_cases he : blockExponent i = s
        · simp [he, c, MvPolynomial.notMem_support_iff.mp hs]
        · simp [he]
      calc
        p.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
        _ = ∑ i : MlIndex h d',
            if blockExponent i = s then c i else 0 := hsumzero.symm
  refine ⟨c, ?_⟩
  ext s
  exact hcoeff s

theorem additive_blockResidual_zero
    (p : MvPolynomial (Fin d' × Fin h) F)
    (hadd : ∀ j : Fin d', ∀ r : MlAssign F h d',
      ∀ x y : Fin h → F,
        MvPolynomial.eval (fun z : Fin d' × Fin h =>
          (blockSet r j (x + y)) z.1 z.2) p =
          MvPolynomial.eval (fun z : Fin d' × Fin h =>
            (blockSet r j x) z.1 z.2) p +
            MvPolynomial.eval (fun z : Fin d' × Fin h =>
              (blockSet r j y) z.1 z.2) p) :
    ∀ j : Fin d', ∀ a : MlAssign F h d',
      MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2)
        (blockZeroPoly p j) = 0 := by
  intro j a
  let f : (Fin h → F) → F := fun s =>
    MvPolynomial.eval (fun x : Fin d' × Fin h =>
      (blockSet a j s) x.1 x.2) p
  have hf : ∀ x y : Fin h → F, f (x + y) = f x + f y := by
    simpa [f] using hadd j a
  have h00 := hf 0 0
  have hfzero : f 0 = 0 := by
    have hcancel : f 0 + f 0 = f 0 + 0 := by
      simpa using h00.symm
    exact add_left_cancel hcancel
  rw [blockZeroPoly_eval p j a]
  simpa [f] using hfzero

theorem lowDeg_additive_residual_mem_innerCode
    (hfield : d' < Fintype.card F)
    (p : MvPolynomial (Fin d' × Fin h) F)
    (hp : p.totalDegree ≤ d')
    (hadd : ∀ j : Fin d', ∀ r : MlAssign F h d',
      ∀ x y : Fin h → F,
        MvPolynomial.eval (fun z : Fin d' × Fin h =>
          (blockSet r j (x + y)) z.1 z.2) p =
          MvPolynomial.eval (fun z : Fin d' × Fin h =>
            (blockSet r j x) z.1 z.2) p +
            MvPolynomial.eval (fun z : Fin d' × Fin h =>
              (blockSet r j y) z.1 z.2) p) :
    ∃ c : MlIndex h d' → F, ∀ a : MlAssign F h d',
      MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) p = mlEncode c a := by
  have hzeroEval := additive_blockResidual_zero p hadd
  have hzeroPoly : ∀ j : Fin d', blockZeroPoly p j = 0 := by
    intro j
    apply blockZeroPoly_eq_zero_of_eval_eq_zero hfield p j hp
    intro a
    exact hzeroEval j a
  obtain ⟨c, hpc⟩ := poly_eq_mlPoly_of_blockZeroPoly_eq_zero p hp hzeroPoly
  refine ⟨c, ?_⟩
  intro a
  rw [hpc]
  exact mlPoly_eval c a

/-- A polynomial of total degree `≤ d'` whose evaluation is not an inner codeword has some block
residual that is not additive. This is the block-selection step in the close case of
Lemma 3.2. -/

theorem exists_nonadditive_blockResidual_of_not_innerCode
    (hfield : d' < Fintype.card F)
    (p : MvPolynomial (Fin d' × Fin h) F)
    (hp : p.totalDegree ≤ d')
    (hnot : ¬ ∃ c : MlIndex h d' → F, ∀ a : MlAssign F h d',
      MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) p = mlEncode c a) :
    ∃ j : Fin d', ∃ r : MlAssign F h d',
      ¬ ∀ x y : Fin h → F,
        MvPolynomial.eval (fun z : Fin d' × Fin h =>
          (blockSet r j (x + y)) z.1 z.2) p =
          MvPolynomial.eval (fun z : Fin d' × Fin h =>
            (blockSet r j x) z.1 z.2) p +
            MvPolynomial.eval (fun z : Fin d' × Fin h =>
              (blockSet r j y) z.1 z.2) p := by
  by_contra hno
  push Not at hno
  apply hnot
  exact lowDeg_additive_residual_mem_innerCode hfield p hp hno

/-! ### Lemma 3.2 and its two external inputs -/

/-- **The total-degree test.**

The paper invokes a `d' + 2`-query total-degree test for the evaluation words of
`d' * h`-variate polynomials of total degree at most `d'`.  We use the
word-only barycentric line test: an affine line is sampled at an injective
tuple `alpha : Fin (d' + 2) ↪ F`, and the coefficient of degree `d' + 1` in
the interpolant is tested for zero.  `PCP.ABSSW.weightedLowDegreeTestValue`
and its soundness theorem give the soundness of this test, with coefficient `1/100000`,
under the finite-field condition `100000 * (d' + 1)^3 ≤ |F|`.

The tester reads only the word; there is no auxiliary line-polynomial oracle.  The field-size
condition is the hypothesis of the soundness theorem it relies on. -/
theorem totalDegreeTest_soundness (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (h d' : ℕ) (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F) :
    ∃ (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand)
      (query : Rand → Fin (d' + 2) → MlAssign F h d')
      (accept : Rand → (Fin (d' + 2) → F) → Prop)
      (row : Rand → Fin (d' + 2) → F) (c : ℝ),
      0 < c ∧
      c = 1 / 100000 ∧
      (∀ R a, accept R a ↔ ∑ i, row R i * a i = 0) ∧
      (∀ w ∈ lowDegFns F h d', ∀ R, accept R fun i => w (query R i)) ∧
      (∀ w : MlAssign F h d' → F,
        c * PCP.RobustLTC.distanceToCode (lowDegFns F h d') w
          ≤ Probability.eventProb fun R => ¬ accept R fun i => w (query R i)) := by
  classical
  have hpow : d' + 1 ≤ (d' + 1) ^ 3 := by
    have hn : 1 ≤ d' + 1 := by omega
    have h₁ : d' + 1 ≤ (d' + 1) * (d' + 1) := by
      calc
        d' + 1 = 1 * (d' + 1) := by simp
        _ ≤ (d' + 1) * (d' + 1) := Nat.mul_le_mul_right _ hn
    have h₂ : (d' + 1) * (d' + 1) ≤ (d' + 1) ^ 3 := by
      calc
        (d' + 1) * (d' + 1) = ((d' + 1) * (d' + 1)) * 1 := by simp
        _ ≤ ((d' + 1) * (d' + 1)) * (d' + 1) :=
          Nat.mul_le_mul_left _ hn
        _ = (d' + 1) ^ 3 := by ring
    exact h₁.trans h₂
  have hbig : d' + 2 ≤ 100000 * (d' + 1) ^ 3 := by
    have htwo : d' + 2 ≤ 2 * (d' + 1) := by omega
    have hconst : 2 * (d' + 1) ≤ 2 * (d' + 1) ^ 3 :=
      Nat.mul_le_mul_left 2 hpow
    have h100000 : 2 * (d' + 1) ^ 3 ≤ 100000 * (d' + 1) ^ 3 := by
      exact Nat.mul_le_mul_right _ (by norm_num)
    exact htwo.trans (hconst.trans h100000)
  have hcard : d' + 2 ≤ Fintype.card F := hbig.trans hfield
  have hroom : d' + 1 < Fintype.card F := by omega
  let Coord := Fin d' × Fin h
  let ecurry : (Coord → F) ≃ MlAssign F h d' :=
    Equiv.curry (Fin d') (Fin h) F
  let ef : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let alpha0 : Fin (d' + 2) ↪ Fin (Fintype.card F) :=
    ⟨fun i => Fin.castLE hcard i, by
      intro i j hij
      exact Fin.castLE_injective hcard hij⟩
  /- The public `LocallyTestable` interface quantifies its random space in `Type`, so
  we code field-valued line data by `Fin (card F)`.  This is a faithful finite
  representation of the same affine-line distribution. -/
  let Rand :=
    ((Coord → Fin (Fintype.card F)) × (Coord → Fin (Fintype.card F))) ×
      (Fin (d' + 2) ↪ Fin (Fintype.card F))
  let decodeF : Fin (Fintype.card F) → F := ef.symm
  let baseField (R : Rand) : Coord → F := fun z => decodeF (R.1.1 z)
  let directionField (R : Rand) : Coord → F := fun z => decodeF (R.1.2 z)
  let alphaField (R : Rand) : Fin (d' + 2) ↪ F :=
    ⟨fun i => decodeF (R.2 i), by
      intro i j hij
      exact R.2.injective (ef.symm.injective hij)⟩
  let query : Rand → Fin (d' + 2) → MlAssign F h d' :=
    fun R i => ecurry (fun z => baseField R z + alphaField R i * directionField R z)
  let accept : Rand → (Fin (d' + 2) → F) → Prop :=
    fun R a => ∑ i : Fin (d' + 2),
      PCP.ABSSW.weightedBarycentricCoefficient (alphaField R) i * a i = 0
  let row : Rand → Fin (d' + 2) → F :=
    fun R i => PCP.ABSSW.weightedBarycentricCoefficient (alphaField R) i
  have hreject_eval (w : MlAssign F h d' → F) (R : Rand) :
      (¬ accept R (fun i => w (query R i))) ↔
        PCP.ABSSW.weightedLowDegreeTestValue (alphaField R) (fun a => w (ecurry a))
          (baseField R) (directionField R) ≠ 0 := by
    rw [PCP.ABSSW.weightedLowDegreeTestValue_eq_barycentricSum]
  have hRand : Nonempty Rand := by
    exact ⟨((fun _ => 0, fun _ => 0), alpha0)⟩
  have hcomplete : ∀ w ∈ lowDegFns F h d', ∀ R,
      accept R (fun i => w (query R i)) := by
    intro w hw R
    rcases hw with ⟨P, hP, rfl⟩
    let f' : (Coord → F) → F := fun a => MvPolynomial.eval a P
    have hline : ∃ q : Polynomial F, q.natDegree ≤ d' ∧
        ∀ t : F, f' (fun z => baseField R z + t * directionField R z) = q.eval t := by
      let q : Polynomial F := MvPolynomial.aeval
        (fun z : Coord =>
          Polynomial.C (baseField R z) + Polynomial.C (directionField R z) * Polynomial.X) P
      have hqdeg : q.natDegree ≤ d' := by
        have hdeg := MvPolynomial.aeval_natDegree_le (m := P.totalDegree) (n := 1) P le_rfl
          (fun z : Coord =>
            Polynomial.C (baseField R z) + Polynomial.C (directionField R z) * Polynomial.X)
          (fun z => by
            refine le_trans (Polynomial.natDegree_add_le _ _) ?_
            refine max_le ?_ ?_
            · simp
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
                Polynomial.natDegree_X_le)
        have hdeg' : q.natDegree ≤ P.totalDegree := by
          simpa [q] using hdeg
        exact hdeg'.trans hP
      refine ⟨q, hqdeg, ?_⟩
      intro t
      dsimp [f', ecurry, q]
      rw [← Polynomial.coe_aeval_eq_eval]
      rw [MvPolynomial.comp_aeval_apply]
      rw [MvPolynomial.aeval_eq_eval]
      have hassignment :
          (fun z : Coord => baseField R z + t * directionField R z) =
            (fun i : Coord =>
              (Polynomial.aeval t)
                (Polynomial.C (baseField R i) +
                  Polynomial.C (directionField R i) * Polynomial.X)) := by
        funext z
        simp
        ring
      rw [hassignment]
    obtain ⟨q, hqdeg, hq⟩ := hline
    have hz := PCP.ABSSW.weightedLowDegreeTestValue_eq_zero_of_line
      (alphaField R) f' (baseField R) (directionField R) q hqdeg hq
    by_contra hacc
    have hne := (hreject_eval
      (fun a : MlAssign F h d' =>
        MvPolynomial.eval (fun x : Coord => a x.1 x.2) P) R).mp hacc
    apply hne
    simpa [f', ecurry, Equiv.curry] using hz
  let c : ℝ := 1 / 100000
  have hc : 0 < c := by norm_num [c]
  refine ⟨Rand, inferInstance, hRand, query, accept, row, c, hc, rfl, ?_, hcomplete, ?_⟩
  · intro R a
    rfl
  intro w
  let f' : (Coord → F) → F := fun a => w (ecurry a)
  let ρ : ℝ := Probability.eventProb fun R : Rand =>
    ¬ accept R (fun i => w (query R i))
  have hρevent : ρ = Probability.eventProb (fun R : Rand =>
      PCP.ABSSW.weightedLowDegreeTestValue (alphaField R) f' (baseField R)
        (directionField R) ≠ 0) := by
    dsimp [ρ]
    apply congrArg Probability.eventProb
    funext R
    apply propext
    simpa [f'] using hreject_eval w R
  let FieldRand :=
    ((Coord → F) × (Coord → F)) × (Fin (d' + 2) ↪ F)
  let randEquiv : Rand ≃ FieldRand :=
    Equiv.prodCongr
      (Equiv.prodCongr
        ((Equiv.refl Coord).arrowCongr ef.symm)
        ((Equiv.refl Coord).arrowCongr ef.symm))
      (Equiv.embeddingCongr (Equiv.refl (Fin (d' + 2))) ef.symm)
  have hρtransport :
      Probability.eventProb (fun R : Rand =>
        PCP.ABSSW.weightedLowDegreeTestValue (alphaField R) f' (baseField R)
          (directionField R) ≠ 0) =
        Probability.eventProb (fun p : FieldRand =>
          PCP.ABSSW.weightedLowDegreeTestValue p.2 f' p.1.1 p.1.2 ≠ 0) := by
    apply Probability.eventProb_equiv randEquiv
    intro R
    have ha : alphaField R = (randEquiv R).2 := by
      ext i
      change ef.symm (R.2 i) = ef.symm (R.2 i)
      rfl
    have hb : baseField R = (randEquiv R).1.1 := by
      funext z
      change ef.symm (R.1.1 z) = ef.symm (R.1.1 z)
      rfl
    have hd : directionField R = (randEquiv R).1.2 := by
      funext z
      change ef.symm (R.1.2 z) = ef.symm (R.1.2 z)
      rfl
    rw [ha, hb, hd]
  have hρfield : ρ = Probability.eventProb (fun p : FieldRand =>
      PCP.ABSSW.weightedLowDegreeTestValue p.2 f' p.1.1 p.1.2 ≠ 0) :=
    hρevent.trans hρtransport
  have hρnonneg : 0 ≤ ρ := by
    dsimp [ρ]
    exact Probability.eventProb_nonneg _
  have hκ_one :
      ((Fintype.card F - (d' + 1) : ℕ) : ℝ) /
          (Fintype.card F : ℝ) ≤ 1 := by
    have hcardpos : (0 : ℝ) < Fintype.card F := by positivity
    apply (div_le_iff₀ hcardpos).2
    have hnat : Fintype.card F - (d' + 1) ≤ Fintype.card F :=
      Nat.sub_le _ _
    have hreal : ((Fintype.card F - (d' + 1) : ℕ) : ℝ) ≤
        (Fintype.card F : ℝ) := by
      exact_mod_cast hnat
    simpa using hreal
  rw [show Probability.eventProb (fun R : Rand => ¬ accept R (fun i => w (query R i))) = ρ by rfl]
  by_cases hsmall :
      (((Fintype.card F - (d' + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) * ρ ≤
        1 / 100000
  · obtain ⟨P, hP, hPdist⟩ := PCP.ABSSW.weightedLowDegreeTest_soundness_of_equiv
      (F := F) (e := Fintype.equivFin Coord) f' hroom hfield (by simpa [hρfield] using hsmall)
    let pWord : MlAssign F h d' → F := fun a =>
      MvPolynomial.eval (fun z : Coord => (ecurry.symm a) z) P
    have hpLow : pWord ∈ lowDegFns F h d' := by
      refine ⟨P, hP, ?_⟩
      funext a
      rfl
    have hdist : PCP.RobustLTC.distanceToCode (lowDegFns F h d') w ≤
        PCP.RobustLTC.relativeDistance w pWord :=
      PCP.RobustLTC.distanceToCode_le hpLow
    have hrel : PCP.RobustLTC.relativeDistance w pWord ≤ 2 * ρ := by
      have hevent :
          Probability.eventProb (fun a : Coord → F =>
            f' a ≠ MvPolynomial.eval a P) =
          Probability.eventProb (fun b : MlAssign F h d' =>
            w b ≠ pWord b) := by
        apply Probability.eventProb_equiv ecurry
        intro a
        dsimp [f', pWord]
        simp
      have hPdist' :
          Probability.eventProb (fun a : Coord → F =>
            f' a ≠ MvPolynomial.eval a P) ≤
            2 * (((Fintype.card F - (d' + 1) : ℕ) : ℝ) /
              (Fintype.card F : ℝ)) * ρ := by
        rw [hρfield]
        exact hPdist
      have hrel_eq :
          Probability.eventProb (fun b : MlAssign F h d' => w b ≠ pWord b) =
            PCP.RobustLTC.relativeDistance w pWord := by
        unfold Probability.eventProb Probability.avg PCP.RobustLTC.relativeDistance
          PCP.RobustLTC.hammingDistance
        have hsum :
            (∑ x : MlAssign F h d',
              if w x ≠ pWord x then (1 : ℝ) else 0) =
              ((Finset.univ.filter (fun x : MlAssign F h d' => w x ≠ pWord x)).card : ℝ) := by
          simpa using
            (Finset.sum_boole (R := ℝ) (fun x : MlAssign F h d' => w x ≠ pWord x)
              (Finset.univ : Finset (MlAssign F h d')))
        have hmain := congrArg (fun z : ℝ => z / (Fintype.card (MlAssign F h d') : ℝ)) hsum
        convert hmain using 1
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : w x = pWord x <;> simp [h]
      rw [← hrel_eq]
      rw [← hevent]
      calc
        Probability.eventProb (fun a : Coord → F =>
            f' a ≠ MvPolynomial.eval a P) ≤
            2 * (((Fintype.card F - (d' + 1) : ℕ) : ℝ) /
              (Fintype.card F : ℝ)) * ρ := hPdist'
        _ ≤ 2 * ρ := by nlinarith
    dsimp [c]
    nlinarith
  · have hlarge : (1 / 100000 : ℝ) < ρ := by
      have hprod : (1 / 100000 : ℝ) <
          ((Fintype.card F - (d' + 1) : ℕ) : ℝ) /
            (Fintype.card F : ℝ) * ρ := lt_of_not_ge hsmall
      have hprod_le :
          ((Fintype.card F - (d' + 1) : ℕ) : ℝ) /
            (Fintype.card F : ℝ) * ρ ≤ ρ :=
        by simpa using mul_le_mul_of_nonneg_right hκ_one hρnonneg
      exact hprod.trans_le hprod_le
    have hzero : (fun _ : MlAssign F h d' => (0 : F)) ∈ lowDegFns F h d' := by
      refine ⟨0, by simp, ?_⟩
      funext a
      simp
    have hdistle : PCP.RobustLTC.distanceToCode (lowDegFns F h d') w ≤ 1 :=
      (PCP.RobustLTC.distanceToCode_le hzero).trans
        (PCP.RobustLTC.Proximity.relativeDistance_le_one_of_nonempty _ _)
    dsimp [c]
    nlinarith


/-- The set of additive (`= F`-linear, over a prime field) functions on a block. -/
def additiveFns (V : Type*) [AddCommGroup V] (F : Type*) [Field F] : Set (V → F) :=
  {g | ∀ x y : V, g (x + y) = g x + g y}

theorem lemma32_eval_agreement_eventProb_le_general
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n h d : ℕ} (P Q : MvPolynomial (Fin n × Fin h) F)
    (hne : P ≠ Q) (hPdeg : P.totalDegree ≤ d) (hQdeg : Q.totalDegree ≤ d) :
    Probability.eventProb (fun a : MlAssign F h n =>
      MvPolynomial.eval (fun x : Fin n × Fin h => a x.1 x.2) P =
        MvPolynomial.eval (fun x : Fin n × Fin h => a x.1 x.2) Q) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
  let e : (Fin n × Fin h) ≃ Fin (Fintype.card (Fin n × Fin h)) :=
    Fintype.equivFin _
  let efun : ((Fin n × Fin h) → F) ≃ (Fin (Fintype.card (Fin n × Fin h)) → F) :=
    e.arrowCongr (Equiv.refl F)
  let ecurry : ((Fin n × Fin h) → F) ≃ MlAssign F h n :=
    Equiv.curry (Fin n) (Fin h) F
  have hPdeg' : (MvPolynomial.rename e P).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_rename_le e P).trans hPdeg
  have hQdeg' : (MvPolynomial.rename e Q).totalDegree ≤ d :=
    (MvPolynomial.totalDegree_rename_le e Q).trans hQdeg
  have hne' : MvPolynomial.rename e P ≠ MvPolynomial.rename e Q := by
    intro h
    apply hne
    exact (MvPolynomial.rename_injective e e.injective) h
  have hfin := Codes.ReedMuller.distance_eventProb_le hne' hPdeg' hQdeg'
  have hprod :
      Probability.eventProb (fun a : (Fin n × Fin h) → F =>
        MvPolynomial.eval a P = MvPolynomial.eval a Q) =
        Probability.eventProb (fun x : Fin (Fintype.card (Fin n × Fin h)) → F =>
          MvPolynomial.eval x (MvPolynomial.rename e P) =
            MvPolynomial.eval x (MvPolynomial.rename e Q)) := by
    apply Probability.eventProb_equiv efun
    intro a
    have ha : efun a ∘ e = a := by
      funext z
      simp [efun, Function.comp_def]
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    rw [ha]
  have hassign :
      Probability.eventProb (fun a : MlAssign F h n =>
        MvPolynomial.eval (fun x : Fin n × Fin h => a x.1 x.2) P =
          MvPolynomial.eval (fun x : Fin n × Fin h => a x.1 x.2) Q) =
        Probability.eventProb (fun a : (Fin n × Fin h) → F =>
          MvPolynomial.eval a P = MvPolynomial.eval a Q) := by
    symm
    apply Probability.eventProb_equiv ecurry
    intro a
    rfl
  rw [hassign, hprod]
  exact hfin

theorem lemma32_eval₂Hom_totalDegree_le
    {α β : Type*} [Fintype α] (p : MvPolynomial α F)
    (subst : α → MvPolynomial β F)
    (hsubst : ∀ x, (subst x).totalDegree ≤ 1)
    {d : ℕ} (hp : p.totalDegree ≤ d) :
    (MvPolynomial.eval₂Hom MvPolynomial.C subst p).totalDegree ≤ d := by
  classical
  rw [p.as_sum]
  simp only [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  calc
    (MvPolynomial.C (p.coeff s) * ∏ x ∈ s.support, subst x ^ s x).totalDegree ≤
        (MvPolynomial.C (p.coeff s)).totalDegree +
          (∏ x ∈ s.support, subst x ^ s x).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ x ∈ s.support, (subst x ^ s x).totalDegree := by
      rw [MvPolynomial.totalDegree_C]
      gcongr
      exact MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ x ∈ s.support, s x := by
      simp only [zero_add]
      apply Finset.sum_le_sum
      intro x hx
      calc
        (subst x ^ s x).totalDegree ≤ s x * (subst x).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
        _ ≤ s x * 1 := Nat.mul_le_mul_left _ (hsubst x)
        _ = s x := Nat.mul_one _
    _ = s.sum (fun _ e => e) := by
      rw [Finsupp.sum]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
    _ ≤ d := hp
/-- In the `d' + 2`-block encoding of a residual BLR check, the block holding the first point
`x`. -/
def lemma32_slotX : Fin (d' + 2) := ⟨0, by omega⟩

/-- The block holding the second point `y`. -/
def lemma32_slotY : Fin (d' + 2) := Fin.succ (0 : Fin (d' + 1))

/-- The block holding the frozen block `k` of the assignment `r`. -/
def lemma32_slotR (k : Fin d') : Fin (d' + 2) := Fin.succ (Fin.succ k)

/-- The `d' + 2`-block assignment `(x, y, r 0, …, r (d' - 1))` that encodes a residual BLR
check at frozen assignment `r` on the points `x` and `y`. -/
def lemma32_embedResidual (r : MlAssign F h d') (x y : Fin h → F) :
    Fin (d' + 2) → Fin h → F :=
  Fin.cases x (fun z => Fin.cases y (fun k => r k) z)

theorem lemma32_embedResidual_slotX
    (r : MlAssign F h d') (x y : Fin h → F) :
    lemma32_embedResidual r x y lemma32_slotX = x := by
  funext i
  simp [lemma32_embedResidual, lemma32_slotX]

theorem lemma32_embedResidual_slotY
    (r : MlAssign F h d') (x y : Fin h → F) :
    lemma32_embedResidual r x y lemma32_slotY = y := by
  funext i
  change Fin.cases x (fun z => Fin.cases y (fun k => r k) z)
      (Fin.succ (0 : Fin (d' + 1))) i = y i
  simp only [Fin.cases_succ, Fin.cases_zero]

theorem lemma32_embedResidual_slotR
    (r : MlAssign F h d') (x y : Fin h → F) (k : Fin d') :
    lemma32_embedResidual r x y (lemma32_slotR k) = r k := by
  funext i
  simp [lemma32_embedResidual, lemma32_slotR]

/-- The substitution sending block `j` to the `x` block and every other block `k` to its
frozen copy. -/
def lemma32_residualSubstX (j : Fin d') : (Fin d' × Fin h) →
    MvPolynomial (Fin (d' + 2) × Fin h) F :=
  fun z => if z.1 = j then MvPolynomial.X (R := F) (lemma32_slotX, z.2)
    else MvPolynomial.X (R := F) (lemma32_slotR z.1, z.2)

/-- The substitution sending block `j` to the `y` block and every other block `k` to its
frozen copy. -/
def lemma32_residualSubstY (j : Fin d') : (Fin d' × Fin h) →
    MvPolynomial (Fin (d' + 2) × Fin h) F :=
  fun z => if z.1 = j then MvPolynomial.X (R := F) (lemma32_slotY, z.2)
    else MvPolynomial.X (R := F) (lemma32_slotR z.1, z.2)

/-- The substitution sending block `j` to the sum of the `x` and `y` blocks and every other
block `k` to its frozen copy. -/
def lemma32_residualSubstAdd (j : Fin d') : (Fin d' × Fin h) →
    MvPolynomial (Fin (d' + 2) × Fin h) F :=
  fun z => if z.1 = j then
      MvPolynomial.X (R := F) (lemma32_slotX, z.2) +
        MvPolynomial.X (R := F) (lemma32_slotY, z.2)
    else MvPolynomial.X (R := F) (lemma32_slotR z.1, z.2)

/-- `p` with block `j` replaced by the `x` block, as a polynomial in `d' + 2` blocks. -/
def lemma32_residualPolyX (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d') :
    MvPolynomial (Fin (d' + 2) × Fin h) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (lemma32_residualSubstX j) p

/-- `p` with block `j` replaced by the `y` block, as a polynomial in `d' + 2` blocks. -/
def lemma32_residualPolyY (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d') :
    MvPolynomial (Fin (d' + 2) × Fin h) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (lemma32_residualSubstY j) p

/-- `p` with block `j` replaced by `x + y`, as a polynomial in `d' + 2` blocks. -/
def lemma32_residualPolyAdd (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d') :
    MvPolynomial (Fin (d' + 2) × Fin h) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (lemma32_residualSubstAdd j) p

/-- The additivity defect `p(x) + p(y) - p(x + y)` of `p` in block `j`, as a polynomial in
`d' + 2` blocks; it vanishes at a point exactly when the residual BLR check passes there. -/
def lemma32_residualDefectPoly (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d') :
    MvPolynomial (Fin (d' + 2) × Fin h) F :=
  lemma32_residualPolyX p j + lemma32_residualPolyY p j - lemma32_residualPolyAdd p j

theorem lemma32_residualSubstX_degree (j : Fin d') :
    ∀ z, (lemma32_residualSubstX (F := F) (h := h) (d' := d') j z).totalDegree ≤ 1 := by
  intro z
  by_cases hz : z.1 = j <;> simp [lemma32_residualSubstX, hz]

theorem lemma32_residualSubstY_degree (j : Fin d') :
    ∀ z, (lemma32_residualSubstY (F := F) (h := h) (d' := d') j z).totalDegree ≤ 1 := by
  intro z
  by_cases hz : z.1 = j <;> simp [lemma32_residualSubstY, hz]

theorem lemma32_residualSubstAdd_degree (j : Fin d') :
    ∀ z, (lemma32_residualSubstAdd (F := F) (h := h) (d' := d') j z).totalDegree ≤ 1 := by
  intro z
  by_cases hz : z.1 = j
  · simp only [lemma32_residualSubstAdd, hz, ite_true]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
  · simp [lemma32_residualSubstAdd, hz]

theorem lemma32_residualPolyX_degree
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (hp : p.totalDegree ≤ d') :
    (lemma32_residualPolyX p j).totalDegree ≤ d' := by
  exact lemma32_eval₂Hom_totalDegree_le p (lemma32_residualSubstX j)
    (lemma32_residualSubstX_degree j) hp

theorem lemma32_residualPolyY_degree
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (hp : p.totalDegree ≤ d') :
    (lemma32_residualPolyY p j).totalDegree ≤ d' := by
  exact lemma32_eval₂Hom_totalDegree_le p (lemma32_residualSubstY j)
    (lemma32_residualSubstY_degree j) hp

theorem lemma32_residualPolyAdd_degree
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (hp : p.totalDegree ≤ d') :
    (lemma32_residualPolyAdd p j).totalDegree ≤ d' := by
  exact lemma32_eval₂Hom_totalDegree_le p (lemma32_residualSubstAdd j)
    (lemma32_residualSubstAdd_degree j) hp

theorem lemma32_residualDefectPoly_degree
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (hp : p.totalDegree ≤ d') :
    (lemma32_residualDefectPoly p j).totalDegree ≤ d' := by
  unfold lemma32_residualDefectPoly
  apply (MvPolynomial.totalDegree_sub _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (lemma32_residualPolyX_degree p j hp) (lemma32_residualPolyY_degree p j hp)
  · exact lemma32_residualPolyAdd_degree p j hp

theorem lemma32_residualPolyX_eval
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (a : Fin (d' + 2) → Fin h → F) :
    MvPolynomial.eval (fun z => a z.1 z.2) (lemma32_residualPolyX p j) =
      MvPolynomial.eval (fun z =>
        (blockSet (fun k i => a (lemma32_slotR k) i) j
          (fun i => a lemma32_slotX i)) z.1 z.2) p := by
  unfold lemma32_residualPolyX
  change MvPolynomial.eval₂ (RingHom.id F) (fun z => a z.1 z.2)
      (MvPolynomial.eval₂ MvPolynomial.C (lemma32_residualSubstX j) p) = _
  rw [← MvPolynomial.eval₂_assoc]
  congr 1
  funext z
  by_cases hz : z.1 = j
  · simp [lemma32_residualSubstX, lemma32_slotX, lemma32_slotR,
      blockSet, hz]
  · simp [lemma32_residualSubstX, lemma32_slotX, lemma32_slotR,
      blockSet, hz]

theorem lemma32_residualPolyY_eval
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (a : Fin (d' + 2) → Fin h → F) :
    MvPolynomial.eval (fun z => a z.1 z.2) (lemma32_residualPolyY p j) =
      MvPolynomial.eval (fun z =>
        (blockSet (fun k i => a (lemma32_slotR k) i) j
          (fun i => a lemma32_slotY i)) z.1 z.2) p := by
  unfold lemma32_residualPolyY
  change MvPolynomial.eval₂ (RingHom.id F) (fun z => a z.1 z.2)
      (MvPolynomial.eval₂ MvPolynomial.C (lemma32_residualSubstY j) p) = _
  rw [← MvPolynomial.eval₂_assoc]
  congr 1
  funext z
  by_cases hz : z.1 = j
  · simp [lemma32_residualSubstY, lemma32_slotY, lemma32_slotR,
      blockSet, hz]
  · simp [lemma32_residualSubstY, lemma32_slotY, lemma32_slotR,
      blockSet, hz]

theorem lemma32_residualPolyAdd_eval
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (a : Fin (d' + 2) → Fin h → F) :
    MvPolynomial.eval (fun z => a z.1 z.2) (lemma32_residualPolyAdd p j) =
      MvPolynomial.eval (fun z =>
        (blockSet (fun k i => a (lemma32_slotR k) i) j
          ((fun i => a lemma32_slotX i) + (fun i => a lemma32_slotY i))) z.1 z.2) p := by
  unfold lemma32_residualPolyAdd
  change MvPolynomial.eval₂ (RingHom.id F) (fun z => a z.1 z.2)
      (MvPolynomial.eval₂ MvPolynomial.C (lemma32_residualSubstAdd j) p) = _
  rw [← MvPolynomial.eval₂_assoc]
  congr 1
  funext z
  by_cases hz : z.1 = j
  · simp [lemma32_residualSubstAdd, lemma32_slotX, lemma32_slotY,
      lemma32_slotR, blockSet, hz]
  · simp [lemma32_residualSubstAdd, lemma32_slotX, lemma32_slotY,
      lemma32_slotR, blockSet, hz]

theorem lemma32_residualDefectPoly_eval
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (a : Fin (d' + 2) → Fin h → F) :
    MvPolynomial.eval (fun z => a z.1 z.2) (lemma32_residualDefectPoly p j) =
      MvPolynomial.eval (fun z =>
        (blockSet (fun k i => a (lemma32_slotR k) i) j
          (fun i => a lemma32_slotX i)) z.1 z.2) p +
      MvPolynomial.eval (fun z =>
        (blockSet (fun k i => a (lemma32_slotR k) i) j
          (fun i => a lemma32_slotY i)) z.1 z.2) p -
      MvPolynomial.eval (fun z =>
        (blockSet (fun k i => a (lemma32_slotR k) i) j
          ((fun i => a lemma32_slotX i) + (fun i => a lemma32_slotY i))) z.1 z.2) p := by
  unfold lemma32_residualDefectPoly
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add]
  rw [lemma32_residualPolyX_eval, lemma32_residualPolyY_eval, lemma32_residualPolyAdd_eval]

theorem lemma32_residualDefectPoly_ne_zero_of_nonadditive
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (r : MlAssign F h d')
    (hbad : ¬ ∀ x y : Fin h → F,
      MvPolynomial.eval (fun z : Fin d' × Fin h =>
        (blockSet r j (x + y)) z.1 z.2) p =
        MvPolynomial.eval (fun z : Fin d' × Fin h =>
          (blockSet r j x) z.1 z.2) p +
          MvPolynomial.eval (fun z : Fin d' × Fin h =>
            (blockSet r j y) z.1 z.2) p) :
    lemma32_residualDefectPoly p j ≠ 0 := by
  intro hzero
  apply hbad
  intro x y
  let a := lemma32_embedResidual r x y
  have haR : (fun k i => a (lemma32_slotR k) i) = r := by
    funext k i
    dsimp [a]
    exact congrFun (lemma32_embedResidual_slotR r x y k) i
  have haX : (fun i => a lemma32_slotX i) = x := by
    funext i
    dsimp [a]
    exact congrFun (lemma32_embedResidual_slotX r x y) i
  have haY : (fun i => a lemma32_slotY i) = y := by
    funext i
    dsimp [a]
    exact congrFun (lemma32_embedResidual_slotY r x y) i
  have he := lemma32_residualDefectPoly_eval p j a
  rw [haR, haX, haY] at he
  rw [hzero] at he
  simp only [MvPolynomial.eval_zero, Pi.zero_apply, map_zero, sub_eq_add_neg] at he
  linear_combination he

/-- The equivalence between `d' + 2`-block assignments and triples (frozen assignment, `x`, `y`)
given by `lemma32_embedResidual`. -/
def lemma32_residualAssignEquiv :
    MlAssign F h (d' + 2) ≃
      MlAssign F h d' × (Fin h → F) × (Fin h → F) :=
  { toFun := fun a =>
      ((fun k i => a (lemma32_slotR k) i), (fun i => a lemma32_slotX i),
        (fun i => a lemma32_slotY i))
    invFun := fun z => lemma32_embedResidual z.1 z.2.1 z.2.2
    left_inv := by
      intro a
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · funext i
        change lemma32_embedResidual
            (fun k i => a (lemma32_slotR k) i) (fun i => a lemma32_slotX i)
            (fun i => a lemma32_slotY i) lemma32_slotX i = a lemma32_slotX i
        exact congrFun (lemma32_embedResidual_slotX _ _ _) i
      · refine Fin.cases ?_ (fun k => ?_) k
        · funext i
          change lemma32_embedResidual
              (fun k i => a (lemma32_slotR k) i) (fun i => a lemma32_slotX i)
              (fun i => a lemma32_slotY i) lemma32_slotY i = a lemma32_slotY i
          exact congrFun (lemma32_embedResidual_slotY _ _ _) i
        · funext i
          change lemma32_embedResidual
              (fun k i => a (lemma32_slotR k) i) (fun i => a lemma32_slotX i)
              (fun i => a lemma32_slotY i) (lemma32_slotR k) i = a (lemma32_slotR k) i
          exact congrFun (lemma32_embedResidual_slotR _ _ _ k) i
    right_inv := by
      intro z
      rcases z with ⟨r, x, y⟩
      simp only [Prod.mk.injEq]
      constructor
      · funext k i
        exact congrFun (lemma32_embedResidual_slotR r x y k) i
      constructor
      · funext i
        exact congrFun (lemma32_embedResidual_slotX r x y) i
      · funext i
        exact congrFun (lemma32_embedResidual_slotY r x y) i }


theorem lemma32_eventProb_first_marginal
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty C] (E : A × B → Prop) :
    Probability.eventProb (fun z : A × B × C => E (z.1, z.2.1)) =
      Probability.eventProb E := by
  classical
  unfold Probability.eventProb
  calc
    Probability.avg (fun z : A × B × C =>
        if E (z.1, z.2.1) then (1 : ℝ) else 0) =
        Probability.avg (fun a : A => Probability.avg (fun z : B × C =>
          if E (a, z.1) then (1 : ℝ) else 0)) := by
      exact PCP.RobustLTC.avg_prod_eq_avg_right _
    _ = Probability.avg (fun a : A => Probability.avg (fun b : B =>
          if E (a, b) then (1 : ℝ) else 0)) := by
      apply congrArg Probability.avg
      funext a
      exact Probability.avg_product_right_const
        (fun b : B => if E (a, b) then (1 : ℝ) else 0)
    _ = Probability.avg (fun z : A × B =>
        if E z then (1 : ℝ) else 0) := by
      symm
      exact PCP.RobustLTC.avg_prod_eq_avg_right
        (fun z : A × B => if E z then (1 : ℝ) else 0)

/-- The swap `(a, x, y) ↦ (a, y, x)`. -/
def lemma32_swapInner
    {A V : Type*} : A × V × V ≃ A × V × V :=
  { toFun := fun z => (z.1, z.2.2, z.2.1)
    invFun := fun z => (z.1, z.2.2, z.2.1)
    left_inv := by intro z; rfl
    right_inv := by intro z; rfl }

/-- The shear `(a, x, y) ↦ (a, x + y, y)`. -/
def lemma32_addFirst
    {A V : Type*} [AddGroup V] : A × V × V ≃ A × V × V :=
  { toFun := fun z => (z.1, z.2.1 + z.2.2, z.2.2)
    invFun := fun z => (z.1, z.2.1 - z.2.2, z.2.2)
    left_inv := by
      intro z
      rcases z with ⟨a, x, y⟩
      simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    right_inv := by
      intro z
      rcases z with ⟨a, x, y⟩
      simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] }

theorem lemma32_residual_disagree_eventProb_eq_avg_distance
    (w : MlAssign F h d' → F) (j : Fin d') (g : (Fin h → F) → F) :
    Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) =>
      blockResidual w j z.1 z.2 ≠ g z.2) =
      Probability.avg (fun r : MlAssign F h d' =>
        PCP.RobustLTC.relativeDistance (blockResidual w j r) g) := by
  calc
    Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) =>
        blockResidual w j z.1 z.2 ≠ g z.2) =
        Probability.avg (fun r : MlAssign F h d' =>
          Probability.eventProb (fun x : Fin h → F =>
            blockResidual w j r x ≠ g x)) := by
      unfold Probability.eventProb
      rw [PCP.RobustLTC.avg_prod_eq_avg_right]
    _ = Probability.avg (fun r : MlAssign F h d' =>
        PCP.RobustLTC.relativeDistance (blockResidual w j r) g) := by
      apply congrArg Probability.avg
      funext r
      exact lemma32_eventProb_disagree_eq_relativeDistance
        (blockResidual w j r) g



theorem lemma32_exists_additive_closest
    (f : (Fin h → F) → F) :
    ∃ g : (Fin h → F) → F, g ∈ additiveFns (Fin h → F) F ∧
      PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F) f =
        PCP.RobustLTC.relativeDistance f g := by
  classical
  let candidates :=
    (Finset.univ : Finset ((Fin h → F) → F)).filter
      (fun g => g ∈ additiveFns (Fin h → F) F)
  have hzero : (fun _ : Fin h → F => (0 : F)) ∈ additiveFns (Fin h → F) F := by
    intro x y
    simp [additiveFns]
  have hcandidates : candidates.Nonempty := by
    exact ⟨fun _ => 0, by simp [candidates, hzero]⟩
  unfold PCP.RobustLTC.distanceToCode
  dsimp
  rw [dite_eq_left hcandidates]
  obtain ⟨g, hg, hmin⟩ :=
    Finset.exists_mem_eq_inf' hcandidates
      (fun g => PCP.RobustLTC.relativeDistance f g)
  have hgcode : g ∈ additiveFns (Fin h → F) F := (Finset.mem_filter.mp hg).2
  exact ⟨g, hgcode, hmin⟩

theorem lemma32_residual_additive_eventProb_le_three_distance_dep
    (w : MlAssign F h d' → F) (j : Fin d')
    (G : MlAssign F h d' → (Fin h → F) → F)
    (hG : ∀ r : MlAssign F h d', G r ∈ additiveFns (Fin h → F) F) :
    Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
      ¬ (blockResidual w j z.1 z.2.1 + blockResidual w j z.1 z.2.2 =
        blockResidual w j z.1 (z.2.1 + z.2.2))) ≤
      3 * Probability.avg (fun r : MlAssign F h d' =>
        PCP.RobustLTC.relativeDistance (blockResidual w j r) (G r)) := by
  have hbad : ∀ z : MlAssign F h d' × (Fin h → F) × (Fin h → F),
      (¬ (blockResidual w j z.1 z.2.1 + blockResidual w j z.1 z.2.2 =
        blockResidual w j z.1 (z.2.1 + z.2.2))) →
      (blockResidual w j z.1 z.2.1 ≠ G z.1 z.2.1) ∨
        (blockResidual w j z.1 z.2.2 ≠ G z.1 z.2.2) ∨
          (blockResidual w j z.1 (z.2.1 + z.2.2) ≠
            G z.1 (z.2.1 + z.2.2)) := by
    intro z hdef
    by_contra hnone
    push Not at hnone
    apply hdef
    rw [hnone.1, hnone.2.1, hnone.2.2]
    exact (hG z.1 z.2.1 z.2.2).symm
  have hunion := Probability.eventProb_union3_le hbad
  have hbase :
      Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) =>
        blockResidual w j z.1 z.2 ≠ G z.1 z.2) =
        Probability.avg (fun r : MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (blockResidual w j r) (G r)) := by
    calc
      Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) =>
          blockResidual w j z.1 z.2 ≠ G z.1 z.2) =
          Probability.avg (fun r : MlAssign F h d' =>
            Probability.eventProb (fun x : Fin h → F =>
              blockResidual w j r x ≠ G r x)) := by
        unfold Probability.eventProb
        rw [PCP.RobustLTC.avg_prod_eq_avg_right]
      _ = _ := by
        apply congrArg Probability.avg
        funext r
        exact lemma32_eventProb_disagree_eq_relativeDistance
          (blockResidual w j r) (G r)
  have hzero :
      Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
        blockResidual w j z.1 z.2.1 ≠ G z.1 z.2.1) =
        Probability.avg (fun r : MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (blockResidual w j r) (G r)) := by
    calc
      _ = Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) =>
          blockResidual w j z.1 z.2 ≠ G z.1 z.2) := by
        exact lemma32_eventProb_first_marginal
          (fun z : MlAssign F h d' × (Fin h → F) =>
            blockResidual w j z.1 z.2 ≠ G z.1 z.2)
      _ = _ := hbase
  have hone :
      Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
        blockResidual w j z.1 z.2.2 ≠ G z.1 z.2.2) =
        Probability.avg (fun r : MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (blockResidual w j r) (G r)) := by
    calc
      _ = Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
          blockResidual w j z.1 z.2.1 ≠ G z.1 z.2.1) := by
        exact Probability.eventProb_equiv (lemma32_swapInner (A := MlAssign F h d')
          (V := Fin h → F)) (fun z =>
            blockResidual w j z.1 z.2.2 ≠ G z.1 z.2.2) (fun z =>
            blockResidual w j z.1 z.2.1 ≠ G z.1 z.2.1) (by intro z; rfl)
      _ = _ := hzero
  have htwo :
      Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
        blockResidual w j z.1 (z.2.1 + z.2.2) ≠
          G z.1 (z.2.1 + z.2.2)) =
        Probability.avg (fun r : MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (blockResidual w j r) (G r)) := by
    calc
      _ = Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
          blockResidual w j z.1 z.2.1 ≠ G z.1 z.2.1) := by
        exact Probability.eventProb_equiv (lemma32_addFirst (A := MlAssign F h d')
          (V := Fin h → F)) (fun z =>
            blockResidual w j z.1 (z.2.1 + z.2.2) ≠
              G z.1 (z.2.1 + z.2.2)) (fun z =>
            blockResidual w j z.1 z.2.1 ≠ G z.1 z.2.1) (by intro z; rfl)
      _ = _ := hzero
  calc
    _ ≤ Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
        blockResidual w j z.1 z.2.1 ≠ G z.1 z.2.1) +
          Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
            blockResidual w j z.1 z.2.2 ≠ G z.1 z.2.2) +
          Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
            blockResidual w j z.1 (z.2.1 + z.2.2) ≠
              G z.1 (z.2.1 + z.2.2)) := hunion
    _ = 3 * Probability.avg (fun r : MlAssign F h d' =>
        PCP.RobustLTC.relativeDistance (blockResidual w j r) (G r)) := by
      rw [hzero, hone, htwo]
      ring

theorem lemma32_residualDefect_additive_eventProb_le
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (r : MlAssign F h d') (hp : p.totalDegree ≤ d')
    (hbad : ¬ ∀ x y : Fin h → F,
      MvPolynomial.eval (fun z : Fin d' × Fin h =>
        (blockSet r j (x + y)) z.1 z.2) p =
        MvPolynomial.eval (fun z : Fin d' × Fin h =>
          (blockSet r j x) z.1 z.2) p +
          MvPolynomial.eval (fun z : Fin d' × Fin h =>
            (blockSet r j y) z.1 z.2) p) :
    Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
      MvPolynomial.eval (fun q : Fin d' × Fin h =>
        (blockSet z.1 j z.2.1) q.1 q.2) p +
          MvPolynomial.eval (fun q : Fin d' × Fin h =>
            (blockSet z.1 j z.2.2) q.1 q.2) p =
            MvPolynomial.eval (fun q : Fin d' × Fin h =>
              (blockSet z.1 j (z.2.1 + z.2.2)) q.1 q.2) p) ≤
      (d' : ℝ) / (Fintype.card F : ℝ) := by
  have hpolyne : lemma32_residualDefectPoly p j ≠ 0 :=
    lemma32_residualDefectPoly_ne_zero_of_nonadditive p j r hbad
  have hsz := lemma32_eval_agreement_eventProb_le_general
    (lemma32_residualDefectPoly p j) 0 hpolyne
    (lemma32_residualDefectPoly_degree p j hp) (by simp)
  have heq :
      Probability.eventProb (fun a : MlAssign F h (d' + 2) =>
        MvPolynomial.eval (fun q : Fin (d' + 2) × Fin h => a q.1 q.2)
            (lemma32_residualDefectPoly p j) = 0) =
        Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
          MvPolynomial.eval (fun q : Fin d' × Fin h =>
            (blockSet z.1 j z.2.1) q.1 q.2) p +
              MvPolynomial.eval (fun q : Fin d' × Fin h =>
                (blockSet z.1 j z.2.2) q.1 q.2) p =
                MvPolynomial.eval (fun q : Fin d' × Fin h =>
                  (blockSet z.1 j (z.2.1 + z.2.2)) q.1 q.2) p) := by
    apply Probability.eventProb_equiv lemma32_residualAssignEquiv
    intro a
    have he := lemma32_residualDefectPoly_eval p j a
    constructor
    · intro hz
      rw [he] at hz
      simp only [lemma32_residualAssignEquiv] at ⊢
      linear_combination hz
    · intro hz
      rw [he]
      simp only [lemma32_residualAssignEquiv] at hz
      linear_combination hz
  rw [← heq]
  simpa using hsz


/-- **The BLR linearity test** ("rejected with constant probability by the `j`-th linearity
test"): the three-query test `f(x) + f(y) = f(x+y)` rejects with probability at least `1/6`
times the distance of `f` from the additive functions, uniformly in the block dimension `h`.
The proof uses the stability of approximate additive homomorphisms on finite groups. -/
theorem blr_soundness (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ c : ℝ, 0 < c ∧ c = 1 / 6 ∧ ∀ h : ℕ, ∀ f : (Fin h → F) → F,
      c * PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F) f
        ≤ Probability.eventProb fun p : (Fin h → F) × (Fin h → F) =>
          ¬ (f p.1 + f p.2 = f (p.1 + p.2)) := by
  classical
  refine ⟨(1 : ℝ) / 6, by norm_num, rfl, ?_⟩
  intro h f
  let δ : ℝ :=
    Probability.eventProb (Grassmann.Affine.AdditiveBLR.additiveFailure f)
  have htarget :
      Probability.eventProb (fun p : (Fin h → F) × (Fin h → F) =>
        ¬ (f p.1 + f p.2 = f (p.1 + p.2))) = δ := by
    dsimp [δ]
    symm
    refine Probability.eventProb_equiv (Equiv.refl ((Fin h → F) × (Fin h → F)))
      (Grassmann.Affine.AdditiveBLR.additiveFailure f)
      (fun p : (Fin h → F) × (Fin h → F) =>
        ¬ (f p.1 + f p.2 = f (p.1 + p.2))) ?_
    intro p
    constructor <;> intro hp heq
    · exact hp heq.symm
    · exact hp heq.symm
  rw [htarget]
  have hδ_nonneg : 0 ≤ δ := by
    dsimp [δ]
    exact Probability.eventProb_nonneg _
  have hzero : (fun _ : (Fin h → F) => (0 : F)) ∈ additiveFns (Fin h → F) F := by
    intro x y
    simp
  letI : Nonempty (Fin h → F) := ⟨fun _ => 0⟩
  have hdist_le_one :
      PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F) f ≤ 1 := by
    exact (PCP.RobustLTC.distanceToCode_le hzero).trans
      (PCP.RobustLTC.Proximity.relativeDistance_le_one_of_nonempty _ _)
  by_cases hsmall : 6 * δ < 1
  · rcases Grassmann.Affine.AdditiveBLR.exists_additive_close_of_additiveFailure_le
      (A := Fin h → F) (B := F) f (ε := δ) le_rfl hsmall with
      ⟨phi, hphi, hclose⟩
    have hmem : phi ∈ additiveFns (Fin h → F) F := by
      exact hphi
    have hdist :
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F) f ≤
          3 * δ := by
      calc
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F) f ≤
            PCP.RobustLTC.relativeDistance f phi :=
          PCP.RobustLTC.distanceToCode_le hmem
        _ = Probability.eventProb (fun x : (Fin h → F) => f x ≠ phi x) :=
          (lemma32_eventProb_disagree_eq_relativeDistance f phi).symm
        _ ≤ 3 * δ := hclose
    nlinarith
  · have hlarge : (1 : ℝ) / 6 ≤ δ := by
      nlinarith
    nlinarith

theorem lemma32_residual_distanceToCode_lower
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (r : MlAssign F h d') (hp : p.totalDegree ≤ d')
    (hbad : ¬ ∀ x y : Fin h → F,
      MvPolynomial.eval (fun z : Fin d' × Fin h =>
        (blockSet r j (x + y)) z.1 z.2) p =
        MvPolynomial.eval (fun z : Fin d' × Fin h =>
          (blockSet r j x) z.1 z.2) p +
          MvPolynomial.eval (fun z : Fin d' × Fin h =>
            (blockSet r j y) z.1 z.2) p) :
    (1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 3 ≤
      Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual (fun a =>
            MvPolynomial.eval (fun z : Fin d' × Fin h => a z.1 z.2) p) j s)) := by
  let w : MlAssign F h d' → F := fun a =>
    MvPolynomial.eval (fun z : Fin d' × Fin h => a z.1 z.2) p
  have heq := lemma32_residualDefect_additive_eventProb_le p j r hp hbad
  have heq' :
      Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
        blockResidual w j z.1 z.2.1 + blockResidual w j z.1 z.2.2 =
          blockResidual w j z.1 (z.2.1 + z.2.2)) ≤
        (d' : ℝ) / (Fintype.card F : ℝ) := by
    simpa [w, blockResidual] using heq
  have hnot := Probability.eventProb_not_eq_one_sub
    (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
      blockResidual w j z.1 z.2.1 + blockResidual w j z.1 z.2.2 =
        blockResidual w j z.1 (z.2.1 + z.2.2))
  have hbad' :
      1 - (d' : ℝ) / (Fintype.card F : ℝ) ≤
        Probability.eventProb (fun z : MlAssign F h d' × (Fin h → F) × (Fin h → F) =>
          ¬ (blockResidual w j z.1 z.2.1 + blockResidual w j z.1 z.2.2 =
            blockResidual w j z.1 (z.2.1 + z.2.2))) := by
    rw [hnot]
    linarith
  have hclosest : ∀ s : MlAssign F h d',
      ∃ g : (Fin h → F) → F, g ∈ additiveFns (Fin h → F) F ∧
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
            (blockResidual w j s) =
          PCP.RobustLTC.relativeDistance (blockResidual w j s) g := by
    intro s
    exact lemma32_exists_additive_closest (blockResidual w j s)
  choose G hG hdist using hclosest
  have hupper := lemma32_residual_additive_eventProb_le_three_distance_dep w j G hG
  have havg :
      (1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 3 ≤
        Probability.avg (fun s : MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (blockResidual w j s) (G s)) := by
    linarith
  calc
    (1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 3 ≤
        Probability.avg (fun s : MlAssign F h d' =>
          PCP.RobustLTC.relativeDistance (blockResidual w j s) (G s)) := havg
    _ = Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual w j s)) := by
      apply congrArg Probability.avg
      funext s
      exact (hdist s).symm

theorem lemma32_avg_residual_distanceToCode_lower
    (p : MvPolynomial (Fin d' × Fin h) F) (j : Fin d')
    (r : MlAssign F h d') (hp : p.totalDegree ≤ d')
    (hbad : ¬ ∀ x y : Fin h → F,
      MvPolynomial.eval (fun z : Fin d' × Fin h =>
        (blockSet r j (x + y)) z.1 z.2) p =
        MvPolynomial.eval (fun z : Fin d' × Fin h =>
          (blockSet r j x) z.1 z.2) p +
          MvPolynomial.eval (fun z : Fin d' × Fin h =>
            (blockSet r j y) z.1 z.2) p) :
    ((1 : ℝ) / (Fintype.card (Fin d') : ℝ)) *
        ((1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 3) ≤
      Probability.avg (fun k : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual (fun a =>
            MvPolynomial.eval (fun z : Fin d' × Fin h => a z.1 z.2) p) k s))) := by
  letI : Nonempty (Fin d') := ⟨j⟩
  let w : MlAssign F h d' → F := fun a =>
    MvPolynomial.eval (fun z : Fin d' × Fin h => a z.1 z.2) p
  let f : Fin d' → ℝ := fun k => Probability.avg (fun s : MlAssign F h d' =>
    PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
      (blockResidual w k s))
  have hfj :
      ((1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 3) ≤ f j := by
    exact lemma32_residual_distanceToCode_lower p j r hp hbad
  have hf_nonneg : ∀ k : Fin d', 0 ≤ f k := by
    intro k
    unfold f Probability.avg
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro s hs
      exact PCP.RobustLTC.distanceToCode_nonneg _ _
    · exact Nat.cast_nonneg _
  have hsum :
      ((1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 3) ≤
        ∑ k : Fin d', f k := by
    exact hfj.trans (Finset.single_le_sum (s := (Finset.univ : Finset (Fin d')))
      (f := f) (fun k _ => hf_nonneg k) (Finset.mem_univ j))
  have hcard : (0 : ℝ) < (Fintype.card (Fin d') : ℝ) := by
    exact_mod_cast Fintype.card_pos
  change ((1 : ℝ) / (Fintype.card (Fin d') : ℝ)) *
      ((1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 3) ≤
    (∑ k : Fin d', f k) / (Fintype.card (Fin d') : ℝ)
  simpa [one_div, div_eq_mul_inv, mul_comm] using
    (div_le_div_iff_of_pos_right hcard).2 hsum


theorem lemma32_avg_blockSet_eq
    (E : MlAssign F h d' → ℝ) (j : Fin d') :
    Probability.avg (fun r : MlAssign F h d' =>
      Probability.avg (fun s : Fin h → F => E (blockSet r j s))) =
      Probability.avg E := by
  classical
  let V := (Fin h → F)
  let A := MlAssign F h d'
  letI : Nonempty V := ⟨0⟩
  calc
    Probability.avg (fun r : A => Probability.avg (fun s : V => E (blockSet r j s))) =
        Probability.avg (fun z : A × V => E (blockSet z.1 j z.2)) := by
      symm
      exact PCP.RobustLTC.avg_prod_eq_avg_right _
    _ = Probability.avg (fun z : (A × V) × V =>
        E (blockSet z.1.1 j z.1.2)) := by
      exact (Probability.avg_product_right_const (α := A × V) (β := V)
        (fun z : A × V => E (blockSet z.1 j z.2))).symm
    _ = Probability.avg (fun z : (A × V) × V =>
        E (blockSet z.1.1 j z.2)) := by
      let swap : (A × V) × V ≃ (A × V) × V :=
        { toFun := fun z => ((z.1.1, z.2), z.1.2)
          invFun := fun z => ((z.1.1, z.2), z.1.2)
          left_inv := by intro z; rfl
          right_inv := by intro z; rfl }
      exact Probability.avg_equiv swap
        (fun z : (A × V) × V => E (blockSet z.1.1 j z.2))
    _ = Probability.avg (fun z : A × V × V => E z.1) := by
      calc
        Probability.avg (fun z : (A × V) × V =>
            E (blockSet z.1.1 j z.2)) =
            Probability.avg (fun z : (A × V) × V =>
              E ((blockResidualSwap j z).1)) := by
          apply congrArg Probability.avg
          funext z
          rfl
        _ = Probability.avg (fun z : A × V × V => E z.1) :=
          Probability.avg_equiv (blockResidualSwap j) (fun z => E z.1)
    _ = Probability.avg (fun a : A => Probability.avg (fun z : V × V => E a)) := by
      exact PCP.RobustLTC.avg_prod_eq_avg_right
        (fun z : A × (V × V) => E z.1)
    _ = Probability.avg (fun a : A => Probability.avg (fun s : V => E a)) := by
      apply congrArg Probability.avg
      funext a
      exact Probability.avg_product_right_const (α := V) (β := V)
        (fun _ : V => E a)
    _ = Probability.avg (fun z : A × V => E z.1) := by
      exact (PCP.RobustLTC.avg_prod_eq_avg_right
        (fun z : A × V => E z.1)).symm
    _ = Probability.avg E := by
      exact Probability.avg_product_right_const E

theorem lemma32_avg_blockResidual_relativeDistance_eq
    (u v : MlAssign F h d' → F) (j : Fin d') :
    Probability.avg (fun r : MlAssign F h d' =>
      PCP.RobustLTC.relativeDistance
        (blockResidual u j r) (blockResidual v j r)) =
      PCP.RobustLTC.relativeDistance u v := by
  calc
    Probability.avg (fun r : MlAssign F h d' =>
      PCP.RobustLTC.relativeDistance
        (blockResidual u j r) (blockResidual v j r)) =
        Probability.avg (fun r : MlAssign F h d' =>
          Probability.eventProb (fun s : Fin h → F =>
            blockResidual u j r s ≠ blockResidual v j r s)) := by
      apply congrArg Probability.avg
      funext r
      exact (lemma32_eventProb_disagree_eq_relativeDistance
        (blockResidual u j r) (blockResidual v j r)).symm
    _ = Probability.avg (fun r : MlAssign F h d' =>
          Probability.avg (fun s : Fin h → F =>
            if blockResidual u j r s ≠ blockResidual v j r s
            then (1 : ℝ) else 0)) := by
      apply congrArg Probability.avg
      funext r
      unfold Probability.eventProb
      apply congrArg Probability.avg
      funext s
      simp
    _ = Probability.avg (fun r : MlAssign F h d' =>
          Probability.avg (fun s : Fin h → F =>
            if u (blockSet r j s) ≠ v (blockSet r j s)
            then (1 : ℝ) else 0)) := by
      rfl
    _ = Probability.avg (fun a : MlAssign F h d' =>
          if u a ≠ v a then (1 : ℝ) else 0) := by
      exact lemma32_avg_blockSet_eq
        (fun a => if u a ≠ v a then (1 : ℝ) else 0) j
    _ = Probability.eventProb (fun a : MlAssign F h d' => u a ≠ v a) := by
      unfold Probability.eventProb
      apply congrArg Probability.avg
      funext a
      simp
    _ = PCP.RobustLTC.relativeDistance u v :=
      lemma32_eventProb_disagree_eq_relativeDistance u v

theorem lemma32_residual_distanceToCode_transfer
    (w p : MlAssign F h d' → F) (j : Fin d') :
    Probability.avg (fun s : MlAssign F h d' =>
      PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
        (blockResidual w j s)) ≥
      Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual p j s)) -
        PCP.RobustLTC.relativeDistance w p := by
  have hclosest : ∀ s : MlAssign F h d',
      ∃ g : (Fin h → F) → F, g ∈ additiveFns (Fin h → F) F ∧
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
            (blockResidual w j s) =
          PCP.RobustLTC.relativeDistance (blockResidual w j s) g := by
    intro s
    exact lemma32_exists_additive_closest (blockResidual w j s)
  choose G hG hdist using hclosest
  have hpoint : ∀ s : MlAssign F h d',
      PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual p j s) -
        PCP.RobustLTC.relativeDistance
          (blockResidual p j s) (blockResidual w j s) ≤
      PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
        (blockResidual w j s) := by
    intro s
    have hle := PCP.RobustLTC.distanceToCode_le (hG s)
      (r := blockResidual p j s) (c := G s)
    have htri := PCP.RobustLTC.relativeDistance_triangle
      (blockResidual p j s) (blockResidual w j s) (G s)
    rw [← hdist s] at htri
    linarith
  have havg := Probability.avg_le_avg hpoint
  calc
    Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual p j s)) -
        PCP.RobustLTC.relativeDistance w p =
      Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
            (blockResidual p j s) -
          PCP.RobustLTC.relativeDistance
            (blockResidual p j s) (blockResidual w j s)) := by
      rw [Probability.avg_sub, lemma32_avg_blockResidual_relativeDistance_eq p w j]
      rw [PCP.RobustLTC.relativeDistance_comm p w]
    _ ≤ Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual w j s)) := havg

/-- The residual triangle inequality, averaged over the block index `j` and the frozen
assignment: the mean residual distance of `w` from the additive functions is at least that of
`p` minus the relative distance between `w` and `p`. -/

theorem lemma32_avg_residual_distanceToCode_transfer
    (hd' : 0 < d') (w p : MlAssign F h d' → F) :
    Probability.avg (fun j : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
      PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
        (blockResidual w j s))) ≥
      Probability.avg (fun j : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual p j s))) -
        PCP.RobustLTC.relativeDistance w p := by
  have hpoint : ∀ j : Fin d',
      Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual p j s)) -
        PCP.RobustLTC.relativeDistance w p ≤
      Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual w j s)) := by
    intro j
    exact lemma32_residual_distanceToCode_transfer w p j
  have havg := Probability.avg_le_avg hpoint
  calc
    Probability.avg (fun j : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual p j s))) -
        PCP.RobustLTC.relativeDistance w p =
      Probability.avg (fun j : Fin d' =>
        (Probability.avg (fun s : MlAssign F h d' =>
          PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
            (blockResidual p j s)) -
          PCP.RobustLTC.relativeDistance w p)) := by
      rw [Probability.avg_sub]
      have hcard : (d' : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt hd')
      simp [Probability.avg, hcard]
    _ ≤ Probability.avg (fun j : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual w j s))) := havg

theorem lemma32_bool_branch_lower {X : Type*} [Fintype X]
    (E₀ E₁ : X → Prop) :
    (1 / 2 : ℝ) * Probability.eventProb E₀ ≤
      Probability.eventProb (fun R : Bool × X => if R.1 then E₀ R.2 else E₁ R.2) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · letI := hX
    have hE₀ : E₀ = fun _ : X => False := by
      funext x
      exact isEmptyElim x
    have hE₁ : E₁ = fun _ : X => False := by
      funext x
      exact isEmptyElim x
    rw [hE₀, hE₁]
    simp [Probability.eventProb, Probability.avg]
  · letI := hX
    rw [Probability.eventProb_prod_eq_avg_right]
    unfold Probability.avg
    rw [Fintype.sum_bool]
    simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, one_div]
    simp
    have hnonneg : 0 ≤ Probability.eventProb E₁ := Probability.eventProb_nonneg _
    linarith

theorem lemma32_bool_branch_lower_right {X : Type*} [Fintype X]
    (E₀ E₁ : X → Prop) :
    (1 / 2 : ℝ) * Probability.eventProb E₁ ≤
      Probability.eventProb (fun R : Bool × X => if R.1 then E₀ R.2 else E₁ R.2) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · letI := hX
    have hE₀ : E₀ = fun _ : X => False := by
      funext x
      exact isEmptyElim x
    have hE₁ : E₁ = fun _ : X => False := by
      funext x
      exact isEmptyElim x
    rw [hE₀, hE₁]
    simp [Probability.eventProb, Probability.avg]
  · letI := hX
    rw [Probability.eventProb_prod_eq_avg_right]
    unfold Probability.avg
    rw [Fintype.sum_bool]
    simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, one_div]
    simp
    have hnonneg : 0 ≤ Probability.eventProb E₀ := Probability.eventProb_nonneg _
    linarith


/-- BLR soundness applied to the average over all frozen-block residuals. This is the inequality
used in Lemma 3.2 after the polynomial residual-distance estimate. -/
theorem innerRejProb_ge_of_avg_blockResidualDistance
    (w : MlAssign F h d' → F) {δ c : ℝ} (hc : 0 < c)
    (hblr : ∀ k : ℕ, ∀ f : (Fin k → F) → F,
      c * PCP.RobustLTC.distanceToCode (additiveFns (Fin k → F) F) f ≤
        Probability.eventProb fun p : (Fin k → F) × (Fin k → F) =>
          ¬ (f p.1 + f p.2 = f (p.1 + p.2)))
    (hδ : δ ≤ Probability.avg (fun j : Fin d' =>
      Probability.avg (fun r : MlAssign F h d' =>
        PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual w j r)))) :
    c * δ ≤ innerRejProb w := by
  have hlocal : Probability.avg (fun j : Fin d' =>
      Probability.avg (fun r : MlAssign F h d' =>
        c * PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
          (blockResidual w j r))) ≤
      Probability.avg (fun j : Fin d' =>
        Probability.avg (fun r : MlAssign F h d' => blockResidualRejProb w j r)) := by
    apply Probability.avg_le_avg
    intro j
    apply Probability.avg_le_avg
    intro r
    simpa [blockResidualRejProb] using hblr h (blockResidual w j r)
  calc
    c * δ ≤ c * Probability.avg (fun j : Fin d' =>
        Probability.avg (fun r : MlAssign F h d' =>
          PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
            (blockResidual w j r))) :=
      mul_le_mul_of_nonneg_left hδ (le_of_lt hc)
    _ = Probability.avg (fun j : Fin d' =>
        Probability.avg (fun r : MlAssign F h d' =>
          c * PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
            (blockResidual w j r))) := by
      rw [← Probability.avg_mul_left]
      apply congrArg Probability.avg
      funext j
      rw [← Probability.avg_mul_left]
    _ ≤ Probability.avg (fun j : Fin d' =>
        Probability.avg (fun r : MlAssign F h d' => blockResidualRejProb w j r)) := hlocal
    _ = innerRejProb w := (innerRejProb_eq_avg_blockResidualRejProb w).symm

/-- **The `0.9 − 0.5 = 0.4` step of GS's proof of Lemma 3.2**: if the expected distance of the
residual `p'` from the linear functions is at least `0.9`, the expected distance of the residual
`w'` from `p'` is less than `0.5`, and the triangle inequality relates the three expectations, then
the expected distance of the residual `w'` from the linear functions exceeds `0.4`. -/
theorem residual_dist_ge {distWLin distPLin distWP : ℝ}
    (htri : distPLin - distWP ≤ distWLin) (hPLin : 0.9 ≤ distPLin) (hWP : distWP < 0.5) :
    0.4 < distWLin := by
  linarith

/-- **The reverse-Markov step of GS's proof of Lemma 3.2** ("with probability at least `0.2`, the
residual `w'` is at least `0.2`-far from being linear"), in scalar form: a `[0,1]`-valued random
variable of mean at least `0.4` exceeds `0.2` with probability at least `0.2`. Here `p` is the
probability of the event `X ≥ 0.2` and `hsplit` is the two-way bound on the mean. -/
theorem reverse_markov {p e : ℝ} (he : 0.4 ≤ e)
    (hsplit : e ≤ p * 1 + (1 - p) * 0.2) : 0.2 ≤ p := by
  linarith

/-- A degree-only lower bound on the coefficient of the concrete Lemma-3.2 tester. -/
def innerUniformCoefficient (d' : ℕ) : ℝ := 1 / (2400000 * (d' : ℝ))

/-- The field-size window makes every term of the Lemma-3.2 coefficient minimum
at least the same positive degree-only bound. -/
theorem lemma32_uniformCoefficient_lower (d' : ℕ) (q : ℝ)
    (hd' : 0 < d') (hq : 2 * (d' : ℝ) ≤ q) :
    let alpha := (1 / (d' : ℝ)) * ((1 - (d' : ℝ) / q) / 3)
    innerUniformCoefficient d' ≤
      min ((1 / 100000 : ℝ) / 2)
        (min ((1 / 100000 : ℝ) * (alpha / 2) / 2)
          ((1 / 6 : ℝ) * alpha / 4)) := by
  unfold innerUniformCoefficient
  have hd : (1 : ℝ) ≤ d' := by exact_mod_cast hd'
  have hdpos : (0 : ℝ) < d' := by positivity
  have hqpos : 0 < q := by linarith
  have hratio : (d' : ℝ) / q ≤ 1 / 2 := by
    apply (div_le_iff₀ hqpos).2
    linarith
  let alpha := (1 / (d' : ℝ)) * ((1 - (d' : ℝ) / q) / 3)
  have halpha : 1 / (6 * (d' : ℝ)) ≤ alpha := by
    have h := mul_le_mul_of_nonneg_left
      (show (1 / 6 : ℝ) ≤ (1 - (d' : ℝ) / q) / 3 by linarith)
      (show 0 ≤ 1 / (d' : ℝ) by positivity)
    dsimp only [alpha]
    calc
      1 / (6 * (d' : ℝ)) = (1 / (d' : ℝ)) * (1 / 6) := by ring
      _ ≤ _ := h
  have hk : 1 / (2400000 * (d' : ℝ)) ≤ alpha / 400000 := by
    have h := div_le_div_of_nonneg_right halpha (by norm_num : (0 : ℝ) ≤ 400000)
    calc
      1 / (2400000 * (d' : ℝ)) = (1 / (6 * (d' : ℝ))) / 400000 := by ring
      _ ≤ _ := h
  have hap : 0 ≤ alpha := (by positivity : (0 : ℝ) ≤ 1 / (6 * (d' : ℝ))).trans halpha
  change _ ≤ min _ (min ((1 / 100000 : ℝ) * (alpha / 2) / 2) ((1 / 6 : ℝ) * alpha / 4))
  refine le_min ?_ (le_min ?_ ?_)
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2400000 * (d' : ℝ))).2
    nlinarith
  · nlinarith
  · nlinarith

/-- **Lemma 3.2**: if the distance of `w' ∈ F^{n'}` from `𝒞'` is `εn'`, then
the probability that the codeword test for `𝒞'` rejects is `Ω(ε)`. It is stated as local
testability of the inner code with `3d' + d' + 2` queries by a tester whose checks are
homogeneous `F`-linear equations.

The proof follows GS's proof of Lemma 3.2: it splits at the total-degree distance threshold, uses
the barycentric total-degree tester when the word is far from low degree, and otherwise selects
the unique nearby polynomial, exposes a nonlinear block residual, averages the residual distance,
and applies the BLR converse. The explicit field-size condition is a hypothesis of the theorem;
it implies the Reed–Muller uniqueness inequality used in the proof. The coefficient is at least
`innerUniformCoefficient d'`, independently of the field and block dimension. -/
theorem lemma3_2_linear (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ)
    (hd' : 0 < d') (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F) :
    ∃ (Rand : Type) (_ : Fintype Rand) (c : ℝ)
      (query : Rand → Fin (innerQueryCount d') →
        Fin (Fintype.card (MlAssign F h d')))
      (accept : Rand → (Fin (innerQueryCount d') → F) → Prop)
      (row : Rand → Fin (innerQueryCount d') → F),
      0 < c ∧
      innerUniformCoefficient d' ≤ c ∧
      (∀ R a, accept R a ↔ ∑ i, row R i * a i = 0) ∧
      (∀ w ∈ (innerCode F h d').codewords, ∀ R,
        accept R fun i => w (query R i)) ∧
      (∀ (w : Fin (Fintype.card (MlAssign F h d')) → F) (ε : ℝ),
        ε ≤ PCP.RobustLTC.distanceToCode (innerCode F h d').codewords w →
        c * ε ≤ Probability.eventProb fun R => ¬ accept R fun i => w (query R i)) := by
  let hpos : 0 < d' := hd'
  have hpow : d' + 1 ≤ (d' + 1) ^ 3 := by
    have hn : 1 ≤ d' + 1 := by omega
    have h₁ : d' + 1 ≤ (d' + 1) * (d' + 1) := by
      calc
        d' + 1 = 1 * (d' + 1) := by simp
        _ ≤ (d' + 1) * (d' + 1) := Nat.mul_le_mul_right _ hn
    have h₂ : (d' + 1) * (d' + 1) ≤ (d' + 1) ^ 3 := by
      calc
        (d' + 1) * (d' + 1) = ((d' + 1) * (d' + 1)) * 1 := by simp
        _ ≤ ((d' + 1) * (d' + 1)) * (d' + 1) :=
          Nat.mul_le_mul_left _ hn
        _ = (d' + 1) ^ 3 := by ring
    exact h₁.trans h₂
  have hbig : d' + 1 ≤ 100000 * (d' + 1) ^ 3 := by
    calc
      d' + 1 ≤ (d' + 1) ^ 3 := hpow
      _ ≤ 100000 * (d' + 1) ^ 3 := by
        simpa using (Nat.mul_le_mul_right ((d' + 1) ^ 3)
          (show 1 ≤ 100000 by norm_num))
  have hfield_lt : d' < Fintype.card F := by
    have hcard : d' + 1 ≤ Fintype.card F := hbig.trans hfield
    omega
  rcases totalDegreeTest_soundness F h d' hfield with
    ⟨RandT, hRandTinst, hRandTnonempty, qT, aT, rowT, cT, hcT,
      hcTvalue, hTrow, hTcomp, hTsound⟩
  letI : Fintype RandT := hRandTinst
  letI : Nonempty RandT := hRandTnonempty
  letI : Nonempty (Fin d') := ⟨⟨0, hpos⟩⟩
  letI : Nonempty (MlAssign F h d') := ⟨fun _ _ => 0⟩
  letI : Nonempty (InnerLinRand F h d') := inferInstance
  rcases blr_soundness F with ⟨cB, hcB, hcBvalue, hB⟩
  let alpha : ℝ :=
    (1 / (Fintype.card (Fin d') : ℝ)) *
      ((1 - (d' : ℝ) / (Fintype.card F : ℝ)) / 3)
  let tau : ℝ := alpha / 2
  have hcardF : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hratio : (d' : ℝ) / (Fintype.card F : ℝ) < 1 := by
    apply (div_lt_iff₀ hcardF).2
    have hcast : (d' : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast hfield_lt
    simpa using hcast
  have halpha : 0 < alpha := by
    dsimp [alpha]
    positivity
  have htau : 0 < tau := by
    dsimp [tau]
    positivity
  let c : ℝ := min (cT / 2) (min (cT * tau / 2) (cB * alpha / 4))
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min_iff.mpr ⟨div_pos hcT (by norm_num),
      lt_min_iff.mpr ⟨div_pos (mul_pos hcT htau) (by norm_num),
        div_pos (mul_pos hcB halpha) (by norm_num)⟩⟩
  have hcT_half : c ≤ cT / 2 := by
    dsimp [c]
    exact min_le_left _ _
  have hcT_tau : c ≤ cT * tau / 2 := by
    dsimp [c]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hcB_alpha : c ≤ cB * alpha / 4 := by
    dsimp [c]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hcUniform : innerUniformCoefficient d' ≤ c := by
    have htwoNat : 2 * d' ≤ Fintype.card F := by omega
    have htwo : 2 * (d' : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast htwoNat
    dsimp only [c, tau, alpha]
    rw [hcTvalue, hcBvalue, Fintype.card_fin]
    exact lemma32_uniformCoefficient_lower d' (Fintype.card F) hd' htwo
  let LinFin := Fin (Fintype.card (InnerLinRand F h d'))
  letI : Nonempty LinFin := ⟨⟨0, Fintype.card_pos⟩⟩
  let decode (z : LinFin) : InnerLinRand F h d' := (Fintype.equivFin _).symm z
  let Rand := Bool × (RandT × LinFin)
  let totalSlot (k : Fin (d' + 2)) : Fin (innerQueryCount d') :=
    ⟨3 * d' + k.1, by
      unfold innerQueryCount
      omega⟩
  let linSlot (k : Fin 3) : Fin (innerQueryCount d') :=
    ⟨k.1, by
      unfold innerQueryCount
      omega⟩
  let query : Rand → Fin (innerQueryCount d') →
      Fin (Fintype.card (MlAssign F h d')) :=
    fun R i =>
      if R.1 then
        if hi : 3 * d' ≤ i.1 then
          assignIdx F h d'
            (qT R.2.1 ⟨i.1 - 3 * d', by
              have hiQ : i.1 < 3 * d' + d' + 2 := by
                simpa [innerQueryCount] using i.isLt
              omega⟩)
        else
          assignIdx F h d' 0
      else
        let lr := decode R.2.2
        if i.1 = 0 then
          assignIdx F h d' lr.2.1
        else if i.1 = 1 then
          assignIdx F h d' (blockSet lr.2.1 lr.1 lr.2.2)
        else if i.1 = 2 then
          assignIdx F h d'
            (blockSet lr.2.1 lr.1 (lr.2.1 lr.1 + lr.2.2))
        else
          assignIdx F h d' 0
  let accept : Rand → (Fin (innerQueryCount d') → F) → Prop :=
    fun R a =>
      if R.1 then
        aT R.2.1 (fun k => a (totalSlot k))
      else
        a (linSlot 0) + a (linSlot 1) = a (linSlot 2)
  let linCoeff : Fin 3 → F := fun k => if k = 2 then -1 else 1
  let row : Rand → Fin (innerQueryCount d') → F := fun R i =>
    if R.1 then
      ∑ k : Fin (d' + 2), if totalSlot k = i then rowT R.2.1 k else 0
    else
      ∑ k : Fin 3, if linSlot k = i then linCoeff k else 0
  have hscatter {q Q : ℕ} (slot : Fin q → Fin Q) (hslot : Function.Injective slot)
      (coeff : Fin q → F) (a : Fin Q → F) :
      (∑ i : Fin Q, (∑ k : Fin q, if slot k = i then coeff k else 0) * a i) =
        ∑ k : Fin q, coeff k * a (slot k) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single (slot k)]
    · simp
    · intro i _ hi
      have hne : slot k ≠ i := Ne.symm hi
      simp [hne]
    · simp
  have htotalSlot : Function.Injective totalSlot := by
    intro i j hij
    apply Fin.ext
    simpa [totalSlot] using congrArg Fin.val hij
  have hlinSlot : Function.Injective linSlot := by
    intro i j hij
    apply Fin.ext
    simpa [linSlot] using congrArg Fin.val hij
  have hrow : ∀ R a, accept R a ↔ ∑ i, row R i * a i = 0 := by
    intro R a
    by_cases hR : R.1
    · rw [show accept R a = aT R.2.1 (fun k => a (totalSlot k)) by
          simp [accept, hR]]
      rw [hTrow]
      have hsum := hscatter totalSlot htotalSlot (rowT R.2.1) a
      simpa [row, hR] using congrArg (fun x => x = 0) hsum.symm
    · rw [show accept R a =
          (a (linSlot 0) + a (linSlot 1) = a (linSlot 2)) by
            simp [accept, hR]]
      have hsum := hscatter linSlot hlinSlot linCoeff a
      rw [show (∑ i, row R i * a i) =
          ∑ k : Fin 3, linCoeff k * a (linSlot k) by
            simpa [row, hR] using hsum]
      simp only [Fin.sum_univ_three]
      dsimp [linCoeff]
      norm_num
      constructor <;> intro hEq <;> linear_combination hEq
  have hcomplete : ∀ w ∈ (innerCode F h d').codewords, ∀ R,
      accept R (fun i => w (query R i)) := by
    rintro w ⟨c', rfl⟩ R
    let c'' : MlIndex h d' → F := fun i => c' (digitEquiv h d' i)
    have hw : (fun a : MlAssign F h d' =>
        mlEncode c'' a) ∈ lowDegFns F h d' := by
      exact innerCodewords_subset_lowDegFns ⟨c'', rfl⟩
    by_cases hR : R.1
    · have hT := hTcomp (fun a : MlAssign F h d' => mlEncode c'' a) hw R.2.1
      rw [show accept R (fun i =>
        (innerCode F h d').encode c' (query R i)) =
          aT R.2.1 (fun k => mlEncode c'' (qT R.2.1 k)) by
            simp only [accept, hR, ↓reduceIte]
            apply congrArg (aT R.2.1)
            funext k
            simp [query, totalSlot, hR, innerCode, c'']]
      exact hT
    · rw [show accept R (fun i =>
        (innerCode F h d').encode c' (query R i)) =
          (mlEncode c'' (decode R.2.2).2.1 +
            mlEncode c'' (blockSet (decode R.2.2).2.1 (decode R.2.2).1
              (decode R.2.2).2.2) =
            mlEncode c''
              (blockSet (decode R.2.2).2.1 (decode R.2.2).1
                ((decode R.2.2).2.1 (decode R.2.2).1 +
                  (decode R.2.2).2.2))) by
            simp only [accept, hR, ↓reduceIte]
            simp [query, linSlot, hR, innerCode, c'']]
      exact mlEncode_blockLin c'' (decode R.2.2).2.1
        (decode R.2.2).1 (decode R.2.2).2.2
  refine ⟨Rand, inferInstance, c, query, accept, row, hc, hcUniform, hrow, hcomplete, ?_⟩
  intro wCode ε hε
  let w : MlAssign F h d' → F := fun a => wCode (assignIdx F h d' a)
  have hε' : ε ≤ PCP.RobustLTC.distanceToCode (innerCodewords F h d') w := by
    rw [← lemma32_innerCodewords_reindex wCode]
    exact hε
  let wzero : MlAssign F h d' → F := mlEncode (fun _ => 0)
  have hzero : wzero ∈ innerCodewords F h d' := by
    exact ⟨fun _ => 0, rfl⟩
  have hdistle :
      PCP.RobustLTC.distanceToCode (innerCodewords F h d') w ≤
        PCP.RobustLTC.relativeDistance w wzero :=
    PCP.RobustLTC.distanceToCode_le hzero
  have hone := PCP.RobustLTC.Proximity.relativeDistance_le_one_of_nonempty
    w wzero
  have hεone : ε ≤ 1 := hε'.trans (hdistle.trans hone)
  let E₀ : (RandT × LinFin) → Prop := fun z =>
    ¬ aT z.1 (fun k => w (qT z.1 k))
  let E₁ : (RandT × LinFin) → Prop := fun z =>
    ¬ blockLinAccepts w (decode z.2)
  have hreject : (fun R : Rand => ¬ accept R (fun i => wCode (query R i))) =
      (fun R : Rand => if R.1 then E₀ R.2 else E₁ R.2) := by
    funext R
    by_cases hR : R.1
    · simp [accept, E₀, query, totalSlot, w, hR]
    · simp [accept, E₁, query, linSlot, w, hR, decode, blockLinAccepts]
  rw [hreject]
  have hE₀ : Probability.eventProb E₀ =
      Probability.eventProb (fun R : RandT => ¬ aT R (fun k => w (qT R k))) := by
    change Probability.eventProb (fun z : RandT × LinFin =>
      ¬ aT z.1 (fun k => w (qT z.1 k))) = _
    rw [Probability.eventProb_prod_eq_avg_right]
    simp_rw [Probability.eventProb_const]
    rfl
  have hE₁ : Probability.eventProb E₁ = innerRejProb w := by
    have hprod : Probability.eventProb E₁ =
        Probability.eventProb (fun z : LinFin => ¬ blockLinAccepts w (decode z)) := by
      change Probability.eventProb (fun z : RandT × LinFin =>
        ¬ blockLinAccepts w (decode z.2)) = _
      rw [Probability.eventProb_prod_eq_avg_left]
      simp_rw [Probability.eventProb_const]
      rfl
    have hfin : Probability.eventProb (fun z : LinFin => ¬ blockLinAccepts w (decode z)) =
        innerRejProb w := by
      symm
      unfold innerRejProb
      apply Probability.eventProb_equiv (Fintype.equivFin (InnerLinRand F h d'))
      intro z
      simp [decode]
    exact hprod.trans hfin
  have hdelta_data := exists_lowDeg_poly_relativeDistance_eq F h d' w
  obtain ⟨p, hp, hpdist⟩ := hdelta_data
  let pWord : MlAssign F h d' → F := fun a =>
    MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) p
  let delta : ℝ := PCP.RobustLTC.distanceToCode (lowDegFns F h d') w
  have hdelta : delta = PCP.RobustLTC.relativeDistance w pWord := by
    simpa [delta, pWord] using hpdist
  by_cases hεzero : ε ≤ 0
  · calc
      c * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hεzero
      _ ≤ Probability.eventProb (fun R : Rand => if R.1 then E₀ R.2 else E₁ R.2) :=
        Probability.eventProb_nonneg _
  have hεpos : 0 < ε := lt_of_not_ge hεzero
  by_cases hfar : tau ≤ delta
  · have htotal : cT * tau ≤
        Probability.eventProb (fun R : RandT => ¬ aT R (fun k => w (qT R k))) := by
      have hsound : cT * delta ≤
          Probability.eventProb (fun R : RandT => ¬ aT R (fun k => w (qT R k))) := by
        simpa [delta] using hTsound w
      exact (mul_le_mul_of_nonneg_left hfar (le_of_lt hcT)).trans hsound
    have hbranch : cT * tau / 2 ≤
        Probability.eventProb (fun R : Rand => if R.1 then E₀ R.2 else E₁ R.2) := by
      calc
        cT * tau / 2 = (1 / 2 : ℝ) * (cT * tau) := by ring
        _ ≤ (1 / 2 : ℝ) * Probability.eventProb E₀ := by
          rw [hE₀]
          exact mul_le_mul_of_nonneg_left htotal (by norm_num)
        _ ≤ _ := lemma32_bool_branch_lower E₀ E₁
    have hce : c * ε ≤ c := by
      calc
        c * ε ≤ c * 1 := mul_le_mul_of_nonneg_left hεone (le_of_lt hc)
        _ = c := by ring
    exact hce.trans (hcT_tau.trans hbranch)
  · have hdelta_tau : delta < tau := lt_of_not_ge hfar
    by_cases hpcode : pWord ∈ innerCodewords F h d'
    · have hεδ : ε ≤ delta := by
        rw [hdelta]
        exact hε'.trans (PCP.RobustLTC.distanceToCode_le hpcode)
      have htotal : cT * ε ≤
          Probability.eventProb (fun R : RandT => ¬ aT R (fun k => w (qT R k))) := by
        have hsound : cT * delta ≤
            Probability.eventProb (fun R : RandT => ¬ aT R (fun k => w (qT R k))) := by
          simpa [delta] using hTsound w
        exact (mul_le_mul_of_nonneg_left hεδ (le_of_lt hcT)).trans hsound
      have hbranch : cT * ε / 2 ≤
          Probability.eventProb (fun R : Rand => if R.1 then E₀ R.2 else E₁ R.2) := by
        calc
          cT * ε / 2 = (1 / 2 : ℝ) * (cT * ε) := by ring
          _ ≤ (1 / 2 : ℝ) * Probability.eventProb E₀ := by
            rw [hE₀]
            exact mul_le_mul_of_nonneg_left htotal (by norm_num)
          _ ≤ _ := lemma32_bool_branch_lower E₀ E₁
      have hscale : c * ε ≤ cT * ε / 2 := by
        calc
          c * ε ≤ (cT / 2) * ε :=
            mul_le_mul_of_nonneg_right hcT_half (le_of_lt hεpos)
          _ = cT * ε / 2 := by ring
      exact hscale.trans hbranch
    · have hnot : ¬ ∃ c' : MlIndex h d' → F, ∀ a : MlAssign F h d',
        MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) p =
          mlEncode c' a := by
        intro h
        apply hpcode
        rcases h with ⟨c', hc'⟩
        refine ⟨c', ?_⟩
        funext a
        exact (hc' a).symm
      obtain ⟨j, r, hbad⟩ :=
        exists_nonadditive_blockResidual_of_not_innerCode hfield_lt p hp hnot
      have hPavg := lemma32_avg_residual_distanceToCode_lower p j r hp hbad
      have hPavg' : alpha ≤
          Probability.avg (fun k : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
            PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
              (blockResidual (fun a =>
                MvPolynomial.eval (fun x : Fin d' × Fin h => a x.1 x.2) p) k s))) := by
        simpa [alpha, pWord] using hPavg
      have hWavg := lemma32_avg_residual_distanceToCode_transfer hpos w pWord
      have hαdelta : alpha - delta ≤
          Probability.avg (fun k : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
            PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
              (blockResidual w k s))) := by
        calc
          alpha - delta ≤
              Probability.avg (fun k : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
                PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
                  (blockResidual pWord k s))) -
                PCP.RobustLTC.relativeDistance w pWord := by
            rw [hdelta]
            linarith
          _ ≤ _ := hWavg
      have hdelta_half : delta < alpha / 2 := by
        simpa [tau] using hdelta_tau
      have hhalf : alpha / 2 ≤
          Probability.avg (fun k : Fin d' => Probability.avg (fun s : MlAssign F h d' =>
            PCP.RobustLTC.distanceToCode (additiveFns (Fin h → F) F)
              (blockResidual w k s))) := by
        linarith
      have hinner := innerRejProb_ge_of_avg_blockResidualDistance
        (w := w) (δ := alpha / 2) (c := cB) hcB hB hhalf
      have hbranch : cB * alpha / 4 ≤
          Probability.eventProb (fun R : Rand => if R.1 then E₀ R.2 else E₁ R.2) := by
        calc
          cB * alpha / 4 = (1 / 2 : ℝ) * (cB * (alpha / 2)) := by ring
          _ ≤ (1 / 2 : ℝ) * Probability.eventProb E₁ := by
            rw [hE₁]
            exact mul_le_mul_of_nonneg_left hinner (by norm_num)
          _ ≤ _ := lemma32_bool_branch_lower_right E₀ E₁
      have hce : c * ε ≤ c := by
        calc
          c * ε ≤ c * 1 := mul_le_mul_of_nonneg_left hεone (le_of_lt hc)
          _ = c := by ring
      exact hce.trans (hcB_alpha.trans hbranch)

/-- **Lemma 3.2** in the `LocallyTestable` form, obtained from `lemma3_2_linear`. The stronger
`lemma3_2_linear` also records the linear check rows that the §3.4 Hadamard emulation needs. -/
theorem lemma3_2 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h d' : ℕ)
    (hd' : 0 < d') (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F) :
    LocallyTestable (innerCode F h d') (innerQueryCount d') := by
  rcases lemma3_2_linear F h d' hd' hfield with
    ⟨Rand, instRand, c, query, accept, _row, hc, _, _hrow, hcomplete, hsound⟩
  letI : Fintype Rand := instRand
  refine ⟨Rand, inferInstance, c, hc, ?_⟩
  exact ⟨{
    query := query
    accept := accept
    completeness := hcomplete
    soundness := hsound
  }⟩

/-- The concrete tester supplied by Lemma 3.2, reindexed to assignment-valued blocks and averaged
over an arbitrary outer block coordinate. -/
theorem exists_innerTester_avg_rejection_ge
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h d' : ℕ) (hd' : 0 < d')
    (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F) :
    ∃ (Rand : Type) (_ : Fintype Rand) (cInner : ℝ), 0 < cInner ∧
      ∃ T : CodewordTester F (innerCode F h d').codewords
          (innerQueryCount d') Rand (fun ε => cInner * ε),
        ∃ row : Rand → Fin (innerQueryCount d') → F,
          (∀ R a, T.accept R a ↔ ∑ i, row R i * a i = 0) ∧
          ∀ {n : ℕ} (w : Fin n × MlAssign F h d' → F),
            cInner * Probability.avg (fun j : Fin n =>
              PCP.RobustLTC.distanceToCode (innerCodewords F h d')
                (fun x => w (j, x))) ≤
              Probability.avg (fun j : Fin n =>
                Probability.eventProb (fun R : Rand =>
                  ¬ T.accept R (fun i =>
                    w (j, (assignIdx F h d').symm (T.query R i))))) := by
  obtain ⟨Rand, instRand, cInner, query, accept, row, hcInner,
      _, hrow, hcomplete, hsound⟩ := lemma3_2_linear F h d' hd' hfield
  letI : Fintype Rand := instRand
  let T : CodewordTester F (innerCode F h d').codewords
      (innerQueryCount d') Rand (fun ε => cInner * ε) := {
    query := query
    accept := accept
    completeness := hcomplete
    soundness := hsound
  }
  refine ⟨Rand, inferInstance, cInner, hcInner, T, row, ?_, ?_⟩
  · intro R a
    exact hrow R a
  intro n w
  have hblock (j : Fin n) :
      cInner * PCP.RobustLTC.distanceToCode (innerCodewords F h d')
          (fun x => w (j, x)) ≤
        Probability.eventProb (fun R : Rand =>
          ¬ T.accept R (fun i =>
            w (j, (assignIdx F h d').symm (T.query R i)))) := by
    let wCode : Fin (Fintype.card (MlAssign F h d')) → F :=
      fun i => w (j, (assignIdx F h d').symm i)
    have hsound := T.soundness wCode
      (PCP.RobustLTC.distanceToCode (innerCode F h d').codewords wCode) (le_refl _)
    rw [lemma32_innerCodewords_reindex wCode] at hsound
    simpa [wCode] using hsound
  have havg := Probability.avg_le_avg hblock
  rw [Probability.avg_mul_left] at havg
  exact havg

/-! ### The concatenated code and its test -/

variable {m n : ℕ}

/-- The base-`h` digit bijection in the shape needed to read an outer-code symbol
`Σ = F^{d+1}` as an inner-code message, given `d + 1 = h^{d'}`. -/
def digitEquiv' {d : ℕ} (hd : d + 1 = h ^ d') : MlIndex h d' ≃ Fin (d + 1) :=
  (digitEquiv h d').trans (finCongr hd.symm)

/-- An outer-code symbol, read as an inner-code message. -/
def symToMl {d : ℕ} (hd : d + 1 = h ^ d') (a : Sym F (d + 1)) : MlIndex h d' → F :=
  fun i => a (digitEquiv' hd i)

omit [Fintype F] [DecidableEq F] in
/-- The base-`h` coefficient vector of the polynomial represented by an outer symbol is exactly
the multilinear message used by the concatenated code. -/
theorem coeffVec_symPoly_eq_symToMl
    {d : ℕ} (hd : d + 1 = h ^ d') (a : Sym F (d + 1)) :
    coeffVec h d' (symPoly a) = symToMl hd a := by
  funext i
  have hb : basePlace i = ((digitEquiv' hd i : Fin (d + 1)) : ℕ) := by
    rw [basePlace_eq_digitEquiv]
    rfl
  rw [coeffVec, symToMl, hb, symPoly_coeff]

omit [Fintype F] [DecidableEq F] in
theorem symToMl_linear {d : ℕ} (hd : d + 1 = h ^ d') (α β : F) (a b : Sym F (d + 1)) :
    symToMl hd (α • a + β • b) = α • symToMl hd a + β • symToMl hd b := by
  funext i; simp [symToMl]

/-- **The concatenated code**: the truncated FS-code of
`PCP.GoldreichSudan.Codes.TruncatedFS` (which assigns to each of the `n` sampled lines a
univariate polynomial of degree `d = h^{d'} − 1`, i.e. a `Σ = F^{d+1}` symbol) composed
coordinatewise with the inner code `𝒞'`, so that the alphabet drops from `F^{d+1}` to `F`. -/
def concatEncode {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (p : MvPolynomial (Fin m) F) : Fin n × MlAssign F h d' → F :=
  fun x => mlEncode (symToMl hd (truncEncode d R p x.1)) x.2

/-- The codeword set of the concatenated code: apply the inner encoder coordinatewise to a
codeword of the randomly truncated outer code. -/
def concatCodewords {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m) :
    Set (Fin n × MlAssign F h d' → F) :=
  Set.range fun a : {a // a ∈ truncCodewords d R} =>
    fun x => mlEncode (symToMl hd (a.1 x.1)) x.2

omit [Fintype F] [DecidableEq F] in
/-- **`F`-linearity of the concatenated code** ("the inner-code is linear
(over `F`), and thus so is also the concatenated code"). -/
theorem concatEncode_linear {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (α β : F) (p q : MvPolynomial (Fin m) F) :
    concatEncode hd R (α • p + β • q) = α • concatEncode hd R p + β • concatEncode hd R q := by
  funext x
  simp only [concatEncode, truncEncode_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [symToMl_linear, mlEncode_linear]
  simp

set_option maxHeartbeats 800000 in
/-- The concatenated-distance triangle used in the soundness proof: pass through the inner
encoding of a decoded outer word, then charge differing decoded/comparison symbols by their
outer Hamming distance. -/
theorem relativeDistance_concat_le_avg_inner_add_outer
    {d : ℕ} (hd : d + 1 = h ^ d')
    (w : Fin n × MlAssign F h d' → F)
    (a b : Fin n → Sym F (d + 1)) :
    PCP.RobustLTC.relativeDistance w
        (fun x => mlEncode (symToMl hd (b x.1)) x.2) ≤
      Probability.avg (fun j : Fin n =>
        PCP.RobustLTC.relativeDistance (fun x => w (j, x))
          (mlEncode (symToMl hd (a j)))) +
        PCP.RobustLTC.relativeDistance a b := by
  classical
  rw [PCP.RobustLTC.relativeDistance_prod_eq_avg_block]
  have htriangle :
      Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (fun x => w (j, x))
            (mlEncode (symToMl hd (b j)))) ≤
        Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (fun x => w (j, x))
              (mlEncode (symToMl hd (a j))) +
            PCP.RobustLTC.relativeDistance (mlEncode (symToMl hd (a j)))
              (mlEncode (symToMl hd (b j)))) := by
    apply Probability.avg_le_avg
    intro j
    exact PCP.RobustLTC.relativeDistance_triangle _ _ _
  have hinner :
      Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (mlEncode (symToMl hd (a j)))
            (mlEncode (symToMl hd (b j)))) ≤
        PCP.RobustLTC.relativeDistance a b := by
    calc
      Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (mlEncode (symToMl hd (a j)))
            (mlEncode (symToMl hd (b j)))) ≤
          Probability.avg (fun j : Fin n => if a j ≠ b j then (1 : ℝ) else 0) := by
        apply Probability.avg_le_avg
        intro j
        by_cases hj : a j = b j
        · simp [hj, PCP.RobustLTC.relativeDistance]
        · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
          exact PCP.RobustLTC.Proximity.relativeDistance_le_one_of_nonempty _ _
      _ = PCP.RobustLTC.relativeDistance a b := by
        rw [← lemma32_eventProb_disagree_eq_relativeDistance a b]
        unfold Probability.eventProb
        apply congrArg Probability.avg
        funext j
        by_cases hj : a j = b j <;> simp [hj]
  calc
    Probability.avg (fun j : Fin n =>
        PCP.RobustLTC.relativeDistance (fun x => w (j, x))
          (mlEncode (symToMl hd (b j)))) ≤
      Probability.avg (fun j : Fin n =>
        PCP.RobustLTC.relativeDistance (fun x => w (j, x))
            (mlEncode (symToMl hd (a j))) +
          PCP.RobustLTC.relativeDistance (mlEncode (symToMl hd (a j)))
            (mlEncode (symToMl hd (b j)))) := htriangle
    _ = Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (fun x => w (j, x))
            (mlEncode (symToMl hd (a j)))) +
        Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (mlEncode (symToMl hd (a j)))
            (mlEncode (symToMl hd (b j)))) := Probability.avg_add _ _
    _ ≤ Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (fun x => w (j, x))
            (mlEncode (symToMl hd (a j)))) +
        PCP.RobustLTC.relativeDistance a b :=
      add_le_add le_rfl hinner

/-- Passing the pointwise concatenated-distance triangle through the attained finite outer
minimum gives the global distance bound for the concatenated codeword set. -/
theorem distanceToCode_concatCodewords_le_avg_inner_add_outer
    {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (w : Fin n × MlAssign F h d' → F)
    (a : Fin n → Sym F (d + 1)) :
    PCP.RobustLTC.distanceToCode (concatCodewords hd R) w ≤
      Probability.avg (fun j : Fin n =>
        PCP.RobustLTC.relativeDistance (fun x => w (j, x))
          (mlEncode (symToMl hd (a j)))) +
        PCP.RobustLTC.distanceToCode (truncCodewords d R) a := by
  obtain ⟨b, hb, hmin⟩ :=
    PCP.RobustLTC.Proximity.exists_closest_word
      (C := truncCodewords d R) (r := a) (truncCodewords_nonempty d R)
  have hconcat :
      (fun x : Fin n × MlAssign F h d' =>
        mlEncode (symToMl hd (b x.1)) x.2) ∈ concatCodewords hd R := by
    exact ⟨⟨b, hb⟩, rfl⟩
  calc
    PCP.RobustLTC.distanceToCode (concatCodewords hd R) w ≤
        PCP.RobustLTC.relativeDistance w
          (fun x => mlEncode (symToMl hd (b x.1)) x.2) :=
      PCP.RobustLTC.distanceToCode_le hconcat
    _ ≤ Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (fun x => w (j, x))
            (mlEncode (symToMl hd (a j)))) +
        PCP.RobustLTC.relativeDistance a b :=
      relativeDistance_concat_le_avg_inner_add_outer hd w a b
    _ = Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (fun x => w (j, x))
            (mlEncode (symToMl hd (a j)))) +
        PCP.RobustLTC.distanceToCode (truncCodewords d R) a := by
      rw [hmin]

/-- The finite inner-code distance of one received block is attained by the inner encoding of an
outer symbol.  The equality `d + 1 = h ^ d'` supplies the coefficient-coordinate
equivalence needed to turn the minimizing multilinear coefficient table into that symbol. -/
theorem exists_innerSymbol_relativeDistance_eq
    {d : ℕ} (hd : d + 1 = h ^ d') (w : MlAssign F h d' → F) :
    ∃ a : Sym F (d + 1),
      PCP.RobustLTC.distanceToCode (innerCodewords F h d') w =
        PCP.RobustLTC.relativeDistance w (mlEncode (symToMl hd a)) := by
  classical
  let candidates :=
    (Finset.univ : Finset (MlAssign F h d' → F)).filter
      (fun g => g ∈ innerCodewords F h d')
  have hzero : (fun _ : MlAssign F h d' => (0 : F)) ∈ innerCodewords F h d' := by
    refine ⟨fun _ => 0, ?_⟩
    funext x
    simp [mlEncode]
  have hcandidates : candidates.Nonempty := by
    exact ⟨fun _ => 0, by simp [candidates, hzero]⟩
  unfold PCP.RobustLTC.distanceToCode
  dsimp
  rw [dite_eq_left hcandidates]
  obtain ⟨g, hg, hmin⟩ :=
    Finset.exists_mem_eq_inf' hcandidates
      (fun g => PCP.RobustLTC.relativeDistance w g)
  have hgcode : g ∈ innerCodewords F h d' := (Finset.mem_filter.mp hg).2
  rcases hgcode with ⟨c, rfl⟩
  let a : Sym F (d + 1) := fun i => c ((digitEquiv' hd).symm i)
  refine ⟨a, hmin.trans ?_⟩
  congr 2
  funext i
  simp [a, symToMl]

/-- Choose closest inner-code symbols in every received block simultaneously, and use them as the
decoded outer word in the concatenated-distance triangle. -/
theorem exists_decodedOuterWord_distance_bridge
    {d : ℕ} (hd : d + 1 = h ^ d')
    (w : Fin n × MlAssign F h d' → F) :
    ∃ a : Fin n → Sym F (d + 1),
      (∀ j : Fin n,
        PCP.RobustLTC.distanceToCode (innerCodewords F h d') (fun x => w (j, x)) =
          PCP.RobustLTC.relativeDistance (fun x => w (j, x))
            (mlEncode (symToMl hd (a j)))) ∧
      ∀ b : Fin n → Sym F (d + 1),
        PCP.RobustLTC.relativeDistance w
            (fun x => mlEncode (symToMl hd (b x.1)) x.2) ≤
          Probability.avg (fun j : Fin n =>
            PCP.RobustLTC.distanceToCode (innerCodewords F h d')
              (fun x => w (j, x))) +
            PCP.RobustLTC.relativeDistance a b := by
  choose a ha using fun j : Fin n =>
    exists_innerSymbol_relativeDistance_eq hd (fun x => w (j, x))
  refine ⟨a, ha, ?_⟩
  intro b
  calc
    PCP.RobustLTC.relativeDistance w
        (fun x => mlEncode (symToMl hd (b x.1)) x.2) ≤
      Probability.avg (fun j : Fin n =>
        PCP.RobustLTC.relativeDistance (fun x => w (j, x))
          (mlEncode (symToMl hd (a j)))) +
        PCP.RobustLTC.relativeDistance a b :=
      relativeDistance_concat_le_avg_inner_add_outer hd w a b
    _ = Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.distanceToCode (innerCodewords F h d')
            (fun x => w (j, x))) +
        PCP.RobustLTC.relativeDistance a b := by
      congr 2
      funext j
      exact (ha j).symm

/-- Under the point-first distribution on `CoveredPoint R`, the expected nonnegative cost of the
selected line is at most the uniform block cost multiplied by the incidence-density factor
`n * |F| / |CoveredPoint R|`. -/
theorem avg_coveredPoint_avgOn_lineCost_le
    (R : Fin n → Line F m) [Nonempty (CoveredPoint R)]
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) :
    Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt => f jt.1)) ≤
      ((n : ℝ) * Fintype.card F / Fintype.card (CoveredPoint R)) *
        Probability.avg f := by
  classical
  let Incidence : CoveredPoint R → Type _ :=
    fun r => {jt : Fin n × F // jt ∈ markedAt R r.1}
  let byEntry : (Σ r : CoveredPoint R, Incidence r) ≃ Fin n × F :=
  {
    toFun z := z.2.1
    invFun jt :=
      ⟨⟨(R jt.1).eval jt.2, ⟨jt, mem_markedAt.mpr rfl⟩⟩,
        ⟨jt, mem_markedAt.mpr rfl⟩⟩
    left_inv := by
      rintro ⟨⟨r, hr⟩, ⟨jt, hjt⟩⟩
      have heq := mem_markedAt.mp hjt
      change (R jt.1).eval jt.2 = r at heq
      subst r
      rfl
    right_inv jt := rfl
  }
  have hpoint (r : CoveredPoint R) :
      Probability.avgOn (markedAt R r.1) (fun jt => f jt.1) ≤
        ∑ jt : Incidence r, f jt.1.1 := by
    have hcard : (markedAt R r.1).card ≠ 0 :=
      Finset.card_ne_zero.mpr r.property
    have hcardPos : (0 : ℝ) < (markedAt R r.1).card := by
      exact_mod_cast Finset.card_pos.mpr r.property
    have hcardOne : (1 : ℝ) ≤ (markedAt R r.1).card := by
      exact_mod_cast Finset.card_pos.mpr r.property
    have hsum :
        (∑ jt : Incidence r, f jt.1.1) =
          (markedAt R r.1).sum (fun jt => f jt.1) := by
      change (∑ jt ∈ (markedAt R r.1).attach, f jt.1.1) =
        (markedAt R r.1).sum (fun jt => f jt.1)
      simpa only [Finset.attach_eq_univ] using
        (Finset.sum_attach (markedAt R r.1) (fun jt => f jt.1))
    have hsumNonneg : 0 ≤ ∑ jt : Incidence r, f jt.1.1 :=
      Finset.sum_nonneg fun jt _ => hf jt.1.1
    rw [Probability.avgOn, dite_eq_right hcard, ← hsum]
    apply (div_le_iff₀ hcardPos).2
    nlinarith
  have havg :
      Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt => f jt.1)) ≤
        Probability.avg (fun r : CoveredPoint R => ∑ jt : Incidence r, f jt.1.1) :=
    Probability.avg_le_avg hpoint
  have hsumEquiv :
      (∑ r : CoveredPoint R, ∑ jt : Incidence r, f jt.1.1) =
        ∑ jt : Fin n × F, f jt.1 := by
    calc
      (∑ r : CoveredPoint R, ∑ jt : Incidence r, f jt.1.1) =
          ∑ z : Σ r : CoveredPoint R, Incidence r, f z.2.1.1 :=
        (Fintype.sum_sigma
          (fun z : Σ r : CoveredPoint R, Incidence r => f z.2.1.1)).symm
      _ = ∑ jt : Fin n × F, f jt.1 :=
        Fintype.sum_equiv byEntry
          (fun z : Σ r : CoveredPoint R, Incidence r => f z.2.1.1)
          (fun jt : Fin n × F => f jt.1)
          (fun _ => rfl)
  have hprodSum :
      (∑ jt : Fin n × F, f jt.1) =
        (Fintype.card F : ℝ) * ∑ j : Fin n, f j := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hn : 0 < n := by
    apply Fin.pos_iff_nonempty.mpr
    let r : CoveredPoint R := Classical.choice inferInstance
    exact ⟨r.property.choose.1⟩
  have hCne : (Fintype.card (CoveredPoint R) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  calc
    Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt => f jt.1)) ≤
        Probability.avg (fun r : CoveredPoint R => ∑ jt : Incidence r, f jt.1.1) := havg
    _ = ((Fintype.card F : ℝ) * ∑ j : Fin n, f j) /
          Fintype.card (CoveredPoint R) := by
      unfold Probability.avg
      rw [hsumEquiv, hprodSum]
    _ = ((n : ℝ) * Fintype.card F / Fintype.card (CoveredPoint R)) *
        Probability.avg f := by
      unfold Probability.avg
      rw [Fintype.card_fin]
      field_simp [hCne, hnne]

/-- The uniform mass of uncovered points is one minus the fraction of ambient points that lie in
`CoveredPoint R`. -/
theorem uncoveredMass_eq_one_sub_coveredPointRatio
    (R : Fin n → Line F m) :
    Probability.avg (fun r : Fin m → F =>
        if (markedAt R r).Nonempty then (0 : ℝ) else 1) =
      1 - (Fintype.card (CoveredPoint R) : ℝ) /
        Fintype.card (Fin m → F) := by
  classical
  let p : (Fin m → F) → Prop := fun r => (markedAt R r).Nonempty
  let U := {r : Fin m → F // ¬ p r}
  letI : Fintype U := Fintype.ofFinite U
  have hsum :
      (∑ r : Fin m → F, if p r then (0 : ℝ) else 1) =
        (Fintype.card U : ℝ) := by
    have hbool := Finset.sum_boole (R := ℝ) (fun r : Fin m → F => ¬ p r)
      (Finset.univ : Finset (Fin m → F))
    let e : ↥((Finset.univ : Finset (Fin m → F)).filter (fun r => ¬ p r)) ≃ U :=
    {
      toFun r := ⟨r.1, (Finset.mem_filter.mp r.2).2⟩
      invFun r := ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
      left_inv r := by cases r; rfl
      right_inv r := by cases r; rfl
    }
    have hcard :
        ((Finset.univ.filter (fun r : Fin m → F => ¬ p r)).card : ℝ) =
          (Fintype.card U : ℝ) := by
      exact_mod_cast (show
        (Finset.univ.filter (fun r : Fin m → F => ¬ p r)).card =
          Fintype.card U by
        simpa only [Fintype.card_coe] using Fintype.card_congr e)
    rw [hcard] at hbool
    calc
      (∑ r : Fin m → F, if p r then (0 : ℝ) else 1) =
          ∑ r : Fin m → F, if ¬ p r then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : p r <;> simp [hr]
      _ = (Fintype.card U : ℝ) := hbool
  have hcompl :
      Fintype.card U =
        Fintype.card (Fin m → F) - Fintype.card (CoveredPoint R) := by
    simpa only [U, p, CoveredPoint] using
      (Fintype.card_subtype_compl p)
  have hle :
      Fintype.card (CoveredPoint R) ≤ Fintype.card (Fin m → F) := by
    exact Fintype.card_subtype_le _
  have hbase : (Fintype.card (Fin m → F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold Probability.avg
  change (∑ r : Fin m → F, if p r then (0 : ℝ) else 1) /
      Fintype.card (Fin m → F) = _
  rw [hsum, hcompl]
  push_cast [Nat.cast_sub hle]
  field_simp [hbase]

/-- An upper bound on uncovered-point mass gives the corresponding lower bound on the number of
covered points. -/
theorem coveredPoint_card_lower_of_uncoveredMass_le
    (R : Fin n → Line F m) {ρ : ℝ}
    (hρ : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ) :
    (1 - ρ) * Fintype.card (Fin m → F) ≤
      Fintype.card (CoveredPoint R) := by
  rw [uncoveredMass_eq_one_sub_coveredPointRatio] at hρ
  have hbase : (0 : ℝ) < Fintype.card (Fin m → F) := by
    exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hbase).mp
  linarith

/-- The line-cost marginal bound with the covered-point denominator eliminated using an explicit
uncovered-mass budget. -/
theorem avg_coveredPoint_avgOn_lineCost_le_of_uncoveredMass
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) :
    Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt => f jt.1)) ≤
      ((n : ℝ) * Fintype.card F /
          ((1 - ρ) * Fintype.card (Fin m → F))) * Probability.avg f := by
  have hbase : (0 : ℝ) < Fintype.card (Fin m → F) := by
    exact_mod_cast Fintype.card_pos
  have hlowerPos : 0 < (1 - ρ) * Fintype.card (Fin m → F) :=
    mul_pos (sub_pos.mpr hρ) hbase
  have hcardLower := coveredPoint_card_lower_of_uncoveredMass_le R huncovered
  have hcardPos : 0 < (Fintype.card (CoveredPoint R) : ℝ) :=
    hlowerPos.trans_le hcardLower
  letI : Nonempty (CoveredPoint R) := Fintype.card_pos_iff.mp (by exact_mod_cast hcardPos)
  let r : CoveredPoint R := Classical.choice inferInstance
  letI : Nonempty (Fin n) := ⟨r.property.choose.1⟩
  have hexact := avg_coveredPoint_avgOn_lineCost_le R f hf
  have hnum : 0 ≤ (n : ℝ) * Fintype.card F := by positivity
  have hfactor :
      (n : ℝ) * Fintype.card F / Fintype.card (CoveredPoint R) ≤
        (n : ℝ) * Fintype.card F /
          ((1 - ρ) * Fintype.card (Fin m → F)) := by
    exact div_le_div_of_nonneg_left hnum hlowerPos hcardLower
  exact hexact.trans (mul_le_mul_of_nonneg_right hfactor (Probability.avg_nonneg hf))

/-- The two-block self-correction estimate specialized to the decoded outer symbols at
two fixed marked entries. -/
theorem eventProb_selfCorrected_pointValueEquality_le
    {d : ℕ} (hd : d + 1 = h ^ d')
    (a : Fin n → Sym F (d + 1))
    (w : Fin n × MlAssign F h d' → F)
    (jt jt' : Fin n × F) (s : Finset F)
    (hs : d' < s.card) (hs0 : 0 ∉ s)
    (hne : pointValue a jt ≠ pointValue a jt') :
    Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
        selfCorrectWord (fun x => w (jt.1, x))
            (powAssign h d' jt.2) b.1 s =
          selfCorrectWord (fun x => w (jt'.1, x))
            (powAssign h d' jt'.2) b.2 s) ≤
      (s.card : ℝ) *
        (PCP.RobustLTC.relativeDistance (fun x => w (jt.1, x))
            (mlEncode (symToMl hd (a jt.1))) +
          PCP.RobustLTC.relativeDistance (fun x => w (jt'.1, x))
            (mlEncode (symToMl hd (a jt'.1)))) := by
  have h := eventProb_selfCorrected_outerEquality_le hd
    (symPoly_natDegree_le (a jt.1)) (symPoly_natDegree_le (a jt'.1))
    (fun x => w (jt.1, x)) (fun x => w (jt'.1, x))
    jt.2 jt'.2 s hs hs0 (by simpa [pointValue] using hne)
  simpa [coeffVec_symPoly_eq_symToMl hd] using h

/-- A decoded outer mismatch is paid for either by a mismatch of the two self-corrected values or
by one of the two block decoding costs. -/
theorem decodedMismatch_le_selfCorrectedMismatch_add_cost
    {d : ℕ} (hd : d + 1 = h ^ d')
    (a : Fin n → Sym F (d + 1))
    (w : Fin n × MlAssign F h d' → F)
    (jt jt' : Fin n × F) (s : Finset F)
    (hs : d' < s.card) (hs0 : 0 ∉ s) :
    (if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0) ≤
      Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
        selfCorrectWord (fun x => w (jt.1, x))
            (powAssign h d' jt.2) b.1 s ≠
          selfCorrectWord (fun x => w (jt'.1, x))
            (powAssign h d' jt'.2) b.2 s) +
      (s.card : ℝ) *
        (PCP.RobustLTC.relativeDistance (fun x => w (jt.1, x))
            (mlEncode (symToMl hd (a jt.1))) +
          PCP.RobustLTC.relativeDistance (fun x => w (jt'.1, x))
            (mlEncode (symToMl hd (a jt'.1)))) := by
  by_cases hne : pointValue a jt ≠ pointValue a jt'
  · rw [ite_eq_left hne]
    have heq := eventProb_selfCorrected_pointValueEquality_le hd a w jt jt' s hs hs0 hne
    have hcomp := Probability.eventProb_not_eq_one_sub
      (fun b : MlAssign F h d' × MlAssign F h d' =>
        selfCorrectWord (fun x => w (jt.1, x))
            (powAssign h d' jt.2) b.1 s ≠
          selfCorrectWord (fun x => w (jt'.1, x))
            (powAssign h d' jt'.2) b.2 s)
    have heqcomp :
        Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
          selfCorrectWord (fun x => w (jt.1, x))
              (powAssign h d' jt.2) b.1 s =
            selfCorrectWord (fun x => w (jt'.1, x))
              (powAssign h d' jt'.2) b.2 s) =
          1 - Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
            selfCorrectWord (fun x => w (jt.1, x))
                (powAssign h d' jt.2) b.1 s ≠
              selfCorrectWord (fun x => w (jt'.1, x))
                (powAssign h d' jt'.2) b.2 s) := by
      simpa only [not_ne_iff] using hcomp
    linarith
  · rw [ite_eq_right hne]
    have hp := Probability.eventProb_nonneg
      (fun b : MlAssign F h d' × MlAssign F h d' =>
        selfCorrectWord (fun x => w (jt.1, x))
            (powAssign h d' jt.2) b.1 s ≠
          selfCorrectWord (fun x => w (jt'.1, x))
            (powAssign h d' jt'.2) b.2 s)
    have h₁ := PCP.RobustLTC.relativeDistance_nonneg
      (fun x => w (jt.1, x)) (mlEncode (symToMl hd (a jt.1)))
    have h₂ := PCP.RobustLTC.relativeDistance_nonneg
      (fun x => w (jt'.1, x)) (mlEncode (symToMl hd (a jt'.1)))
    positivity

/-- Averaging the decoded-mismatch inequality in the paper's point-first order charges the two
self-correction errors to twice the uniform mean block decoding cost. -/
theorem avg_decodedMismatch_le_avg_selfCorrectedMismatch_add_globalCost
    {d : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    (a : Fin n → Sym F (d + 1))
    (w : Fin n × MlAssign F h d' → F)
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s) :
    Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0))) ≤
      Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        2 * (s.card : ℝ) *
          ((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F))) *
          Probability.avg (fun j : Fin n =>
            PCP.RobustLTC.relativeDistance (fun x => w (j, x))
              (mlEncode (symToMl hd (a j)))) := by
  classical
  let cost : Fin n → ℝ := fun j =>
    PCP.RobustLTC.relativeDistance (fun x => w (j, x))
      (mlEncode (symToMl hd (a j)))
  let correctedMismatch : (Fin n × F) → (Fin n × F) → ℝ := fun jt jt' =>
    Probability.eventProb (fun b : MlAssign F h d' × MlAssign F h d' =>
      selfCorrectWord (fun x => w (jt.1, x))
          (powAssign h d' jt.2) b.1 s ≠
        selfCorrectWord (fun x => w (jt'.1, x))
          (powAssign h d' jt'.2) b.2 s)
  have havgOnMono (S : Finset (Fin n × F))
      {f g : (Fin n × F) → ℝ} (hfg : ∀ x ∈ S, f x ≤ g x) :
      Probability.avgOn S f ≤ Probability.avgOn S g := by
    unfold Probability.avgOn
    by_cases hS : S.card = 0
    · simp [hS]
    · simp only [hS, ↓reduceDIte]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum hfg) (by positivity)
  have havgOnAdd (S : Finset (Fin n × F)) (hS : S.Nonempty)
      (f g : (Fin n × F) → ℝ) :
      Probability.avgOn S (fun x => f x + g x) = Probability.avgOn S f + Probability.avgOn S g := by
    unfold Probability.avgOn
    simp only [Finset.card_ne_zero.mpr hS, ↓reduceDIte, Finset.sum_add_distrib]
    ring
  have havgOnMulLeft (S : Finset (Fin n × F)) (hS : S.Nonempty)
      (c : ℝ) (f : (Fin n × F) → ℝ) :
      Probability.avgOn S (fun x => c * f x) = c * Probability.avgOn S f := by
    unfold Probability.avgOn
    simp only [Finset.card_ne_zero.mpr hS, ↓reduceDIte]
    rw [← Finset.mul_sum]
    ring
  have havgOnConst (S : Finset (Fin n × F)) (hS : S.Nonempty)
      (c : ℝ) : Probability.avgOn S (fun _ => c) = c := by
    unfold Probability.avgOn
    simp only [Finset.card_ne_zero.mpr hS, ↓reduceDIte, Finset.sum_const,
      nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr hS
    field_simp [hcard]
  have hpoint (r : CoveredPoint R) :
      Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0)) ≤
        Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' => correctedMismatch jt jt')) +
          2 * (s.card : ℝ) *
            Probability.avgOn (markedAt R r.1) (fun jt => cost jt.1) := by
    let S := markedAt R r.1
    have hS : S.Nonempty := r.property
    have hinner (jt : Fin n × F) (hjt : jt ∈ S) :
        Probability.avgOn S (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0) ≤
          Probability.avgOn S (fun jt' =>
            correctedMismatch jt jt' + (s.card : ℝ) * (cost jt.1 + cost jt'.1)) := by
      apply havgOnMono
      intro jt' _
      simpa only [cost, correctedMismatch] using
        (decodedMismatch_le_selfCorrectedMismatch_add_cost
          hd a w jt jt' s hs hs0)
    have houter := havgOnMono S (fun jt hjt => hinner jt hjt)
    calc
      Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0)) =
          Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' =>
              if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0)) := by rfl
      _ ≤ Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' =>
              correctedMismatch jt jt' +
                (s.card : ℝ) * (cost jt.1 + cost jt'.1))) := houter
      _ = Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' => correctedMismatch jt jt') +
              Probability.avgOn S (fun jt' =>
                (s.card : ℝ) * (cost jt.1 + cost jt'.1))) := by
        apply congrArg (Probability.avgOn S)
        funext jt
        exact havgOnAdd S hS _ _
      _ = Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' => correctedMismatch jt jt')) +
          Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' =>
              (s.card : ℝ) * (cost jt.1 + cost jt'.1))) :=
        havgOnAdd S hS _ _
      _ = Probability.avgOn S (fun jt =>
            Probability.avgOn S (fun jt' => correctedMismatch jt jt')) +
          2 * (s.card : ℝ) * Probability.avgOn S (fun jt => cost jt.1) := by
        congr 1
        calc
          Probability.avgOn S (fun jt =>
              Probability.avgOn S (fun jt' =>
                (s.card : ℝ) * (cost jt.1 + cost jt'.1))) =
              Probability.avgOn S (fun jt =>
                (s.card : ℝ) * Probability.avgOn S (fun jt' =>
                  cost jt.1 + cost jt'.1)) := by
            apply congrArg (Probability.avgOn S)
            funext jt
            exact havgOnMulLeft S hS (s.card : ℝ)
              (fun jt' => cost jt.1 + cost jt'.1)
          _ = Probability.avgOn S (fun jt =>
                (s.card : ℝ) *
                  (cost jt.1 + Probability.avgOn S (fun jt' => cost jt'.1))) := by
            apply congrArg (Probability.avgOn S)
            funext jt
            rw [havgOnAdd S hS, havgOnConst S hS]
          _ = (s.card : ℝ) *
                Probability.avgOn S (fun jt =>
                  cost jt.1 + Probability.avgOn S (fun jt' => cost jt'.1)) :=
            havgOnMulLeft S hS (s.card : ℝ) _
          _ = (s.card : ℝ) *
                (Probability.avgOn S (fun jt => cost jt.1) +
                  Probability.avgOn S (fun _ => Probability.avgOn S (fun jt' => cost jt'.1))) := by
            rw [havgOnAdd S hS]
          _ = 2 * (s.card : ℝ) * Probability.avgOn S (fun jt => cost jt.1) := by
            rw [havgOnConst S hS]
            ring
  have havg := Probability.avg_le_avg hpoint
  have hcostNonneg (j : Fin n) : 0 ≤ cost j :=
    PCP.RobustLTC.relativeDistance_nonneg _ _
  have hcost := avg_coveredPoint_avgOn_lineCost_le_of_uncoveredMass
    R hρ huncovered cost hcostNonneg
  calc
    Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' =>
            if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0))) ≤
        Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' => correctedMismatch jt jt')) +
            2 * (s.card : ℝ) *
              Probability.avgOn (markedAt R r.1) (fun jt => cost jt.1)) := havg
    _ = Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' => correctedMismatch jt jt'))) +
        2 * (s.card : ℝ) *
          Probability.avg (fun r : CoveredPoint R =>
            Probability.avgOn (markedAt R r.1) (fun jt => cost jt.1)) := by
      rw [Probability.avg_add, Probability.avg_mul_left]
    _ ≤ Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' => correctedMismatch jt jt'))) +
        2 * (s.card : ℝ) *
          (((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F))) * Probability.avg cost) := by
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left hcost
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    _ = Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        2 * (s.card : ℝ) *
          ((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F))) *
          Probability.avg (fun j : Fin n =>
            PCP.RobustLTC.relativeDistance (fun x => w (j, x))
              (mlEncode (symToMl hd (a j)))) := by
      dsimp only [correctedMismatch, cost]
      ring

/-- The outer `RejectsFar` lower bound survives self-corrected emulation, with the two decoded
block errors charged by the point-first incidence factor. -/
theorem rejectsFar_distance_le_avg_selfCorrectedMismatch_add_globalCost
    {d : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    (a : Fin n → Sym F (d + 1))
    (w : Fin n × MlAssign F h d' → F)
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s)
    {c γ : ℝ}
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c γ) :
    c * PCP.RobustLTC.distanceToCode (truncCodewords d R) a - γ ≤
      Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        2 * (s.card : ℝ) *
          ((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F))) *
          Probability.avg (fun j : Fin n =>
            PCP.RobustLTC.relativeDistance (fun x => w (j, x))
              (mlEncode (symToMl hd (a j)))) := by
  calc
    c * PCP.RobustLTC.distanceToCode (truncCodewords d R) a - γ ≤
        (truncTester d R).rejProb a := hR a
    _ = Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              if pointValue a jt ≠ pointValue a jt' then (1 : ℝ) else 0))) :=
      truncTester_rejProb_eq a
    _ ≤ Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        2 * (s.card : ℝ) *
          ((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F))) *
          Probability.avg (fun j : Fin n =>
            PCP.RobustLTC.relativeDistance (fun x => w (j, x))
              (mlEncode (symToMl hd (a j)))) :=
      avg_decodedMismatch_le_avg_selfCorrectedMismatch_add_globalCost
        hd R hρ huncovered a w s hs hs0

/-- The main soundness inequality for the concatenated code, with the decoded outer word
eliminated: the only term besides the self-corrected rejection probability is the mean
distance of the received blocks from the inner code. -/
theorem concatDistance_le_avg_selfCorrectedMismatch_add_innerDistance
    {d : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    (w : Fin n × MlAssign F h d' → F)
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s)
    {c γ : ℝ} (hc : 0 ≤ c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c γ) :
    c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) w - γ ≤
      Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        (c + 2 * (s.card : ℝ) *
          ((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F)))) *
          Probability.avg (fun j : Fin n =>
            PCP.RobustLTC.distanceToCode (innerCodewords F h d')
              (fun x => w (j, x))) := by
  obtain ⟨a, ha, _hbridge⟩ := exists_decodedOuterWord_distance_bridge hd w
  have hcost :
      Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.relativeDistance (fun x => w (j, x))
            (mlEncode (symToMl hd (a j)))) =
        Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.distanceToCode (innerCodewords F h d')
            (fun x => w (j, x))) := by
    apply congrArg Probability.avg
    funext j
    exact (ha j).symm
  have hdist := distanceToCode_concatCodewords_le_avg_inner_add_outer hd R w a
  rw [hcost] at hdist
  have houter := rejectsFar_distance_le_avg_selfCorrectedMismatch_add_globalCost
    hd R hρ huncovered a w s hs hs0 hR
  rw [hcost] at houter
  calc
    c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) w - γ ≤
        c * (Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.distanceToCode (innerCodewords F h d')
            (fun x => w (j, x))) +
          PCP.RobustLTC.distanceToCode (truncCodewords d R) a) - γ :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hdist hc) γ
    _ = c * Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.distanceToCode (innerCodewords F h d')
            (fun x => w (j, x))) +
        (c * PCP.RobustLTC.distanceToCode (truncCodewords d R) a - γ) := by
      ring
    _ ≤ c * Probability.avg (fun j : Fin n =>
          PCP.RobustLTC.distanceToCode (innerCodewords F h d')
            (fun x => w (j, x))) +
        (Probability.avg (fun r : CoveredPoint R =>
            Probability.avgOn (markedAt R r.1) (fun jt =>
              Probability.avgOn (markedAt R r.1) (fun jt' =>
                Probability.eventProb
                  (fun b : MlAssign F h d' × MlAssign F h d' =>
                    selfCorrectWord (fun x => w (jt.1, x))
                        (powAssign h d' jt.2) b.1 s ≠
                      selfCorrectWord (fun x => w (jt'.1, x))
                        (powAssign h d' jt'.2) b.2 s)))) +
          2 * (s.card : ℝ) *
            ((n : ℝ) * Fintype.card F /
              ((1 - ρ) * Fintype.card (Fin m → F))) *
            Probability.avg (fun j : Fin n =>
              PCP.RobustLTC.distanceToCode (innerCodewords F h d')
                (fun x => w (j, x)))) :=
      add_le_add (le_refl _) houter
    _ = Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        (c + 2 * (s.card : ℝ) *
          ((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F)))) *
          Probability.avg (fun j : Fin n =>
            PCP.RobustLTC.distanceToCode (innerCodewords F h d')
              (fun x => w (j, x))) := by
      ring

/-- The two soundness contributions of the concatenated test, with the Lemma 3.2 inner tester
bounding the averaged inner-block distance. This is the weighted form before the two rejection
experiments are combined into one tester by a random choice. -/
theorem exists_innerTester_weighted_concatSoundness
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h d' : ℕ) (hd' : 0 < d')
    (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F)
    {d m n : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s)
    {c γ : ℝ} (hc : 0 ≤ c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c γ) :
    ∃ (Rand : Type) (_ : Fintype Rand) (cInner : ℝ), 0 < cInner ∧
      ∃ T : CodewordTester F (innerCode F h d').codewords
          (innerQueryCount d') Rand (fun ε => cInner * ε),
        ∃ row : Rand → Fin (innerQueryCount d') → F,
          (∀ r a, T.accept r a ↔ ∑ i, row r i * a i = 0) ∧
          ∀ w : Fin n × MlAssign F h d' → F,
            cInner * (c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) w - γ) ≤
              cInner * Probability.avg (fun r : CoveredPoint R =>
                Probability.avgOn (markedAt R r.1) (fun jt =>
                  Probability.avgOn (markedAt R r.1) (fun jt' =>
                    Probability.eventProb
                      (fun b : MlAssign F h d' × MlAssign F h d' =>
                        selfCorrectWord (fun x => w (jt.1, x))
                            (powAssign h d' jt.2) b.1 s ≠
                          selfCorrectWord (fun x => w (jt'.1, x))
                            (powAssign h d' jt'.2) b.2 s)))) +
                (c + 2 * (s.card : ℝ) *
                  ((n : ℝ) * Fintype.card F /
                    ((1 - ρ) * Fintype.card (Fin m → F)))) *
                  Probability.avg (fun j : Fin n =>
                    Probability.eventProb (fun r : Rand =>
                      ¬ T.accept r (fun i =>
                        w (j, (assignIdx F h d').symm (T.query r i))))) := by
  obtain ⟨Rand, instRand, cInner, hcInner, T, row, hrow, hT⟩ :=
    exists_innerTester_avg_rejection_ge F h d' hd' hfield
  letI : Fintype Rand := instRand
  refine ⟨Rand, inferInstance, cInner, hcInner, T, row, hrow, ?_⟩
  intro w
  have hden : 0 < (1 - ρ) * Fintype.card (Fin m → F) := by
    positivity
  have hratio :
      0 ≤ (n : ℝ) * Fintype.card F /
        ((1 - ρ) * Fintype.card (Fin m → F)) := by
    exact div_nonneg (by positivity) hden.le
  have hweight :
      0 ≤ c + 2 * (s.card : ℝ) *
        ((n : ℝ) * Fintype.card F /
          ((1 - ρ) * Fintype.card (Fin m → F))) := by
    positivity
  have hcore := concatDistance_le_avg_selfCorrectedMismatch_add_innerDistance
    hd R hρ huncovered w s hs hs0 hc hR
  have hscaled := mul_le_mul_of_nonneg_left hcore hcInner.le
  have hinner := hT w
  have hinnerScaled := mul_le_mul_of_nonneg_left hinner hweight
  calc
    cInner * (c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) w - γ) ≤
        cInner * (Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
          (c + 2 * (s.card : ℝ) *
            ((n : ℝ) * Fintype.card F /
              ((1 - ρ) * Fintype.card (Fin m → F)))) *
            Probability.avg (fun j : Fin n =>
              PCP.RobustLTC.distanceToCode (innerCodewords F h d')
                (fun x => w (j, x)))) := hscaled
    _ = cInner * Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        (c + 2 * (s.card : ℝ) *
          ((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F)))) *
          (cInner * Probability.avg (fun j : Fin n =>
            PCP.RobustLTC.distanceToCode (innerCodewords F h d')
              (fun x => w (j, x)))) := by
      ring
    _ ≤ cInner * Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun x => w (jt.1, x))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun x => w (jt'.1, x))
                      (powAssign h d' jt'.2) b.2 s)))) +
        (c + 2 * (s.card : ℝ) *
          ((n : ℝ) * Fintype.card F /
            ((1 - ρ) * Fintype.card (Fin m → F)))) *
          Probability.avg (fun j : Fin n =>
            Probability.eventProb (fun r : Rand =>
              ¬ T.accept r (fun i =>
                w (j, (assignIdx F h d').symm (T.query r i))))) :=
      add_le_add (le_refl _) hinnerScaled

/-- The randomness of the self-corrected outer check: the point-first line pair and one
independent self-correction direction for each selected line. -/
abbrev SelfCorrectedOuterRand (R : Fin n → Line F m) (h d' : ℕ) :=
  PointFirstTruncRand R × (MlAssign F h d' × MlAssign F h d')

/-- The `2|s|` queried concatenated-code coordinates of the self-corrected outer check. -/
def selfCorrectedOuterQuery (R : Fin n → Line F m) (h d' : ℕ) (s : Finset F)
    (x : SelfCorrectedOuterRand R h d') (i : Fin (2 * s.card)) :
    Fin n × MlAssign F h d' :=
  let zi : Fin 2 × Fin s.card := finProdFinEquiv.symm i
  let jt : Fin n × F :=
    if zi.1 = 0 then pointFirstLeftEntry x.1 else pointFirstRightEntry x.1
  let b : MlAssign F h d' := if zi.1 = 0 then x.2.1 else x.2.2
  (jt.1, powAssign h d' jt.2 + ((s.equivFin.symm zi.2).1 : F) • b)

/-- The comparison of the two Lagrange interpolation sums read by the outer check. -/
def selfCorrectedOuterAccept (s : Finset F) (a : Fin (2 * s.card) → F) : Prop :=
  (∑ i : Fin s.card,
      a (finProdFinEquiv ((0 : Fin 2), i)) *
        (Lagrange.basis s id (s.equivFin.symm i).1).eval 0) =
    ∑ i : Fin s.card,
      a (finProdFinEquiv ((1 : Fin 2), i)) *
        (Lagrange.basis s id (s.equivFin.symm i).1).eval 0

/-- The coefficient row of the self-corrected outer equality: the first interpolation sum has
positive coefficients and the second has their negatives. -/
def selfCorrectedOuterRow (s : Finset F) (i : Fin (2 * s.card)) : F :=
  let zi : Fin 2 × Fin s.card := finProdFinEquiv.symm i
  (if zi.1 = 0 then 1 else -1) *
    (Lagrange.basis s id (s.equivFin.symm zi.2).1).eval 0

/-- The self-corrected outer check is one homogeneous linear equation in its queried answers,
as required by the Notes paragraph of GS §3.3. -/
theorem selfCorrectedOuterAccept_iff_sum_row (s : Finset F)
    (a : Fin (2 * s.card) → F) :
    selfCorrectedOuterAccept s a ↔
      ∑ i, selfCorrectedOuterRow s i * a i = 0 := by
  rw [selfCorrectedOuterAccept, ← sub_eq_zero]
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun i : Fin (2 * s.card) => selfCorrectedOuterRow s i * a i)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [selfCorrectedOuterRow, Equiv.symm_apply_apply, Fin.isValue, ↓reduceIte]
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  simp only [mul_comm, one_mul, neg_one_mul, neg_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- Reading `selfCorrectedOuterQuery` from a product-indexed word gives exactly the two
`selfCorrectWord` values used in the soundness analysis. -/
theorem selfCorrectedOuterAccept_iff
    (R : Fin n → Line F m) (w : Fin n × MlAssign F h d' → F)
    (s : Finset F) (x : SelfCorrectedOuterRand R h d') :
    selfCorrectedOuterAccept s (fun i => w (selfCorrectedOuterQuery R h d' s x i)) ↔
      selfCorrectWord (fun y => w ((pointFirstLeftEntry x.1).1, y))
          (powAssign h d' (pointFirstLeftEntry x.1).2) x.2.1 s =
        selfCorrectWord (fun y => w ((pointFirstRightEntry x.1).1, y))
          (powAssign h d' (pointFirstRightEntry x.1).2) x.2.2 s := by
  classical
  have hleft :
      (∑ i : Fin s.card,
          w (selfCorrectedOuterQuery R h d' s x
              (finProdFinEquiv ((0 : Fin 2), i))) *
            (Lagrange.basis s id (s.equivFin.symm i).1).eval 0) =
        ∑ t ∈ s,
          w ((pointFirstLeftEntry x.1).1,
              powAssign h d' (pointFirstLeftEntry x.1).2 + t • x.2.1) *
            (Lagrange.basis s id t).eval 0 := by
    calc
      _ = ∑ t : {t // t ∈ s},
          w ((pointFirstLeftEntry x.1).1,
              powAssign h d' (pointFirstLeftEntry x.1).2 + (t : F) • x.2.1) *
            (Lagrange.basis s id (t : F)).eval 0 := by
        simpa [selfCorrectedOuterQuery] using
          (Equiv.sum_comp s.equivFin.symm (fun t : {t // t ∈ s} =>
            w ((pointFirstLeftEntry x.1).1,
                powAssign h d' (pointFirstLeftEntry x.1).2 + (t : F) • x.2.1) *
              (Lagrange.basis s id (t : F)).eval 0))
      _ = _ := by
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach s (fun t =>
            w ((pointFirstLeftEntry x.1).1,
                powAssign h d' (pointFirstLeftEntry x.1).2 + t • x.2.1) *
              (Lagrange.basis s id t).eval 0))
  have hright :
      (∑ i : Fin s.card,
          w (selfCorrectedOuterQuery R h d' s x
              (finProdFinEquiv ((1 : Fin 2), i))) *
            (Lagrange.basis s id (s.equivFin.symm i).1).eval 0) =
        ∑ t ∈ s,
          w ((pointFirstRightEntry x.1).1,
              powAssign h d' (pointFirstRightEntry x.1).2 + t • x.2.2) *
            (Lagrange.basis s id t).eval 0 := by
    calc
      _ = ∑ t : {t // t ∈ s},
          w ((pointFirstRightEntry x.1).1,
              powAssign h d' (pointFirstRightEntry x.1).2 + (t : F) • x.2.2) *
            (Lagrange.basis s id (t : F)).eval 0 := by
        simpa [selfCorrectedOuterQuery] using
          (Equiv.sum_comp s.equivFin.symm (fun t : {t // t ∈ s} =>
            w ((pointFirstRightEntry x.1).1,
                powAssign h d' (pointFirstRightEntry x.1).2 + (t : F) • x.2.2) *
              (Lagrange.basis s id (t : F)).eval 0))
      _ = _ := by
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach s (fun t =>
            w ((pointFirstRightEntry x.1).1,
                powAssign h d' (pointFirstRightEntry x.1).2 + t • x.2.2) *
              (Lagrange.basis s id t).eval 0))
  unfold selfCorrectedOuterAccept selfCorrectWord
  rw [hleft, hright]

set_option maxHeartbeats 800000 in
/-- The rejection probability of the outer check equals the covered-point / marked-entry /
direction average appearing in the self-correction soundness theorem. -/
theorem selfCorrectedOuter_eventProb_eq
    (R : Fin n → Line F m) [Nonempty (CoveredPoint R)]
    (w : Fin n × MlAssign F h d' → F) (s : Finset F) :
    Probability.eventProb (fun x : SelfCorrectedOuterRand R h d' =>
        ¬ selfCorrectedOuterAccept s
          (fun i => w (selfCorrectedOuterQuery R h d' s x i))) =
      Probability.avg (fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) (fun jt =>
          Probability.avgOn (markedAt R r.1) (fun jt' =>
            Probability.eventProb
              (fun b : MlAssign F h d' × MlAssign F h d' =>
                selfCorrectWord (fun y => w (jt.1, y))
                    (powAssign h d' jt.2) b.1 s ≠
                  selfCorrectWord (fun y => w (jt'.1, y))
                    (powAssign h d' jt'.2) b.2 s)))) := by
  classical
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  let mismatch (r : CoveredPoint R) (τ σ : CoveredPointChoice R) : ℝ :=
    Probability.eventProb
      (fun b : MlAssign F h d' × MlAssign F h d' =>
        selfCorrectWord (fun y => w ((τ r).1.1, y))
            (powAssign h d' (τ r).1.2) b.1 s ≠
          selfCorrectWord (fun y => w ((σ r).1.1, y))
            (powAssign h d' (σ r).1.2) b.2 s)
  have hevent :
      (fun x : SelfCorrectedOuterRand R h d' =>
          ¬ selfCorrectedOuterAccept s
            (fun i => w (selfCorrectedOuterQuery R h d' s x i))) =
        fun x =>
          selfCorrectWord (fun y => w ((pointFirstLeftEntry x.1).1, y))
                (powAssign h d' (pointFirstLeftEntry x.1).2) x.2.1 s ≠
            selfCorrectWord (fun y => w ((pointFirstRightEntry x.1).1, y))
              (powAssign h d' (pointFirstRightEntry x.1).2) x.2.2 s := by
    funext x
    apply propext
    exact not_congr (selfCorrectedOuterAccept_iff R w s x)
  rw [hevent]
  calc
    Probability.eventProb (fun x : SelfCorrectedOuterRand R h d' =>
        selfCorrectWord (fun y => w ((pointFirstLeftEntry x.1).1, y))
              (powAssign h d' (pointFirstLeftEntry x.1).2) x.2.1 s ≠
          selfCorrectWord (fun y => w ((pointFirstRightEntry x.1).1, y))
            (powAssign h d' (pointFirstRightEntry x.1).2) x.2.2 s) =
        Probability.avg (fun x : PointFirstTruncRand R =>
          Probability.eventProb
            (fun b : MlAssign F h d' × MlAssign F h d' =>
              selfCorrectWord (fun y => w ((pointFirstLeftEntry x).1, y))
                    (powAssign h d' (pointFirstLeftEntry x).2) b.1 s ≠
                selfCorrectWord (fun y => w ((pointFirstRightEntry x).1, y))
                  (powAssign h d' (pointFirstRightEntry x).2) b.2 s)) := by
      exact Probability.eventProb_prod_eq_avg_right
        (A := PointFirstTruncRand R)
        (B := MlAssign F h d' × MlAssign F h d')
        (fun xb =>
          selfCorrectWord (fun y => w ((pointFirstLeftEntry xb.1).1, y))
                (powAssign h d' (pointFirstLeftEntry xb.1).2) xb.2.1 s ≠
            selfCorrectWord (fun y => w ((pointFirstRightEntry xb.1).1, y))
              (powAssign h d' (pointFirstRightEntry xb.1).2) xb.2.2 s)
    _ = Probability.avg (fun r : CoveredPoint R =>
          Probability.avg (fun τ : CoveredPointChoice R =>
            Probability.avg (fun σ : CoveredPointChoice R => mismatch r τ σ))) := by
      change Probability.avg (fun x : CoveredPoint R ×
          (CoveredPointChoice R × CoveredPointChoice R) =>
            mismatch x.1 x.2.1 x.2.2) = _
      calc
        _ = Probability.avg (fun r : CoveredPoint R =>
            Probability.avg (fun z : CoveredPointChoice R × CoveredPointChoice R =>
              mismatch r z.1 z.2)) :=
          Probability.avg_prod_eq_avg_avg
            (α := CoveredPoint R)
            (β := CoveredPointChoice R × CoveredPointChoice R)
            (fun r z => mismatch r z.1 z.2)
        _ = _ := by
          apply congrArg Probability.avg
          funext r
          exact Probability.avg_prod_eq_avg_avg
            (α := CoveredPointChoice R) (β := CoveredPointChoice R)
            (fun τ σ => mismatch r τ σ)
    _ = Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun y => w (jt.1, y))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun y => w (jt'.1, y))
                      (powAssign h d' jt'.2) b.2 s)))) := by
      apply congrArg Probability.avg
      funext r
      rw [← avg_coveredPointChoice_eval r]
      apply congrArg Probability.avg
      funext τ
      rw [← avg_coveredPointChoice_eval r]

/-- The coordinate equivalence between the product index set of the concatenated code and `Fin`
of its cardinality, as required by `CodewordTester`. -/
def concatIndex (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n h d' : ℕ) :
    Fin n × MlAssign F h d' ≃ Fin (Fintype.card (Fin n × MlAssign F h d')) :=
  Fintype.equivFin _

/-- The concatenated codeword set in the `Fin` coordinates required by `CodewordTester`. -/
def concatCodewordsFin {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m) :
    Set (Fin (Fintype.card (Fin n × MlAssign F h d')) → F) :=
  {w | PCP.RobustLTC.MProduct.reindexWord (concatIndex F n h d').symm w ∈
    concatCodewords hd R}

/-- The concatenated code as a `Code` on coefficient messages: a bounded-total-degree polynomial
message, the truncated line-polynomial outer encoding, and the coordinatewise multilinear inner
encoding. -/
def concatCode {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m) :
    Code F (Fintype.card (ExpLE m d))
      (Fintype.card (Fin n × MlAssign F h d')) where
  encode c := fun i =>
    concatEncode hd R
      (msgPoly d fun e => c (Fintype.equivFin (ExpLE m d) e))
      ((concatIndex F n h d').symm i)

/-- The codewords of the coefficient-message `concatCode` are exactly the reindexed
product-coordinate concatenated codewords used by the §3.3 soundness proof. -/
theorem concatCode_codewords_eq {d : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) :
    (concatCode hd R).codewords = concatCodewordsFin hd R := by
  classical
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    change PCP.RobustLTC.MProduct.reindexWord (concatIndex F n h d').symm
        ((concatCode hd R).encode c) ∈ concatCodewords hd R
    let p : MvPolynomial (Fin m) F :=
      msgPoly d fun e => c (Fintype.equivFin (ExpLE m d) e)
    have hp : p.totalDegree ≤ d := msgPoly_totalDegree_le _
    refine ⟨⟨truncEncode d R p, ⟨p, hp, rfl⟩⟩, ?_⟩
    funext x
    simp [PCP.RobustLTC.MProduct.reindexWord, concatCode, concatEncode, p]
  · intro hw
    change PCP.RobustLTC.MProduct.reindexWord (concatIndex F n h d').symm w ∈
      concatCodewords hd R at hw
    rcases hw with ⟨a, ha⟩
    rcases a.2 with ⟨p, hp, hap⟩
    let c₀ : ExpLE m d → F :=
      polySpaceCoeffEquiv (F := F) (m := m) (d := d)
        ⟨p, mem_polySpace.mpr hp⟩
    let c : Fin (Fintype.card (ExpLE m d)) → F :=
      fun i => c₀ ((Fintype.equivFin (ExpLE m d)).symm i)
    have hc : (fun e => c (Fintype.equivFin (ExpLE m d) e)) = c₀ := by
      funext e
      simp [c]
    have hp' : (msgPoly d c₀ : MvPolynomial (Fin m) F) = p := by
      exact congrArg Subtype.val
        ((polySpaceCoeffEquiv (F := F) (m := m) (d := d)).left_inv
          ⟨p, mem_polySpace.mpr hp⟩)
    refine ⟨c, ?_⟩
    funext i
    let x := (concatIndex F n h d').symm i
    have hax := congrFun ha x
    have hpoly :
        msgPoly d (fun e => c (Fintype.equivFin (ExpLE m d) e)) = p := by
      rw [hc, hp']
    simpa [concatCode, hpoly, concatEncode, hap, x,
      PCP.RobustLTC.MProduct.reindexWord] using hax

/-- The concatenated `Code` is `F`-linear, by the coefficient-polynomial equivalence and the
coordinatewise linearity of the outer and inner encoders. -/
theorem concatCode_isLinearCode {d : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) : IsLinearCode (concatCode hd R) := by
  intro α β p q
  funext i
  have hc : (fun e =>
      (α • p + β • q) (Fintype.equivFin (ExpLE m d) e)) =
      α • (fun e => p (Fintype.equivFin (ExpLE m d) e)) +
        β • (fun e => q (Fintype.equivFin (ExpLE m d) e)) := by
    funext e
    simp
  change concatEncode hd R (msgPoly d (fun e =>
      (α • p + β • q) (Fintype.equivFin (ExpLE m d) e)))
        ((concatIndex F n h d').symm i) =
    (α • concatEncode hd R
      (msgPoly d (fun e => p (Fintype.equivFin (ExpLE m d) e))))
        ((concatIndex F n h d').symm i) +
      (β • concatEncode hd R
        (msgPoly d (fun e => q (Fintype.equivFin (ExpLE m d) e))))
          ((concatIndex F n h d').symm i)
  rw [hc, msgPoly_linear, concatEncode_linear]
  simp

/-- The concatenated block length is the outer line count times the complete inner evaluation
table length `|F|^(d'h)`. -/
theorem concatCode_length_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n h d' : ℕ) :
    Fintype.card (Fin n × MlAssign F h d') =
      n * Fintype.card F ^ (d' * h) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_mlAssign]

/-- The product-indexed concatenated codeword set is nonempty. -/
theorem concatCodewords_nonempty {d : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) : (concatCodewords hd R).Nonempty := by
  obtain ⟨a, ha⟩ := truncCodewords_nonempty d R
  exact ⟨fun x => mlEncode (symToMl hd (a x.1)) x.2, ⟨⟨a, ha⟩, rfl⟩⟩

/-- Distance to the concatenated code is unchanged by the product-to-`Fin` coordinate reindexing
used by the tester. -/
theorem distanceToCode_concatCodewordsFin_eq
    {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (w : Fin (Fintype.card (Fin n × MlAssign F h d')) → F) :
    PCP.RobustLTC.distanceToCode (concatCodewordsFin hd R) w =
      PCP.RobustLTC.distanceToCode (concatCodewords hd R)
        (fun x => w (concatIndex F n h d' x)) := by
  exact PCP.RobustLTC.MProduct.distanceToCode_reindex_eq
    (concatIndex F n h d').symm (concatCodewords hd R)
      (concatCodewords_nonempty hd R) w

/-- The randomness of the concatenated tester: all outer and inner coins, and a Boolean that
chooses which of the two checks (the self-corrected outer check or the inner test) is run. -/
abbrev ConcatTesterRand (R : Fin n → Line F m) (h d' : ℕ) (Rand : Type*) :=
  Bool × (SelfCorrectedOuterRand R h d' × Option (Fin n × Rand))

/-- Adding one dummy outcome to a finite random type dilutes every original event by at most a
factor of two. This keeps the concatenated tester's random type nonempty even if the inner
tester's random type is empty. -/
theorem eventProb_option_some_lower {A : Type*} [Fintype A] (E : A → Prop) :
    (1 / 2 : ℝ) * Probability.eventProb E ≤
      Probability.eventProb (fun o : Option A =>
        match o with
        | some a => E a
        | none => False) := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [Fintype.card_option, Fintype.sum_option]
  simp only [ite_false, zero_add, Nat.cast_add, Nat.cast_one]
  have hsum : 0 ≤ ∑ a : A, if E a then (1 : ℝ) else 0 := by
    positivity
  by_cases hA : Fintype.card A = 0
  · simp [hA]
  · have hcardPos : (0 : ℝ) < Fintype.card A := by
      exact_mod_cast Nat.pos_of_ne_zero hA
    have hcardOne : (1 : ℝ) ≤ Fintype.card A := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA
    calc
      (1 / 2 : ℝ) *
          ((∑ a : A, if E a then (1 : ℝ) else 0) / Fintype.card A) =
          (∑ a : A, if E a then (1 : ℝ) else 0) /
            (2 * Fintype.card A) := by ring
      _ ≤ (∑ a : A, if E a then (1 : ℝ) else 0) /
          (Fintype.card A + 1) := by
        apply div_le_div_of_nonneg_left hsum (by positivity)
        nlinarith

/-- Queries of the concatenated tester. Two disjoint query segments hold the outer
self-correction reads and the inner tester reads; the segment of the check not chosen is
ignored. -/
def concatTesterQuery {Rand : Type*} [Fintype Rand] {rejectRate : ℝ → ℝ}
    (R : Fin n → Line F m) (h d' : ℕ) (s : Finset F)
    (T : CodewordTester F (innerCode F h d').codewords
      (innerQueryCount d') Rand rejectRate)
    (x : ConcatTesterRand R h d' Rand)
    (i : Fin (2 * s.card + innerQueryCount d')) :
    Fin (Fintype.card (Fin n × MlAssign F h d')) :=
  match finSumFinEquiv.symm i with
  | Sum.inl oi => concatIndex F n h d' (selfCorrectedOuterQuery R h d' s x.2.1 oi)
  | Sum.inr ii =>
      match x.2.2 with
      | some jr => concatIndex F n h d'
          (jr.1, (assignIdx F h d').symm (T.query jr.2 ii))
      | none => concatIndex F n h d' ((pointFirstLeftEntry x.2.1.1).1, 0)

/-- Acceptance of the concatenated tester, which reads only the query segment of the chosen
check. -/
def concatTesterAccept {Rand : Type*} [Fintype Rand] {rejectRate : ℝ → ℝ}
    (R : Fin n → Line F m) (s : Finset F)
    (T : CodewordTester F (innerCode F h d').codewords
      (innerQueryCount d') Rand rejectRate)
    (x : ConcatTesterRand R h d' Rand)
    (a : Fin (2 * s.card + innerQueryCount d') → F) : Prop :=
  if x.1 then
    selfCorrectedOuterAccept s (fun i => a (finSumFinEquiv (Sum.inl i)))
  else
    match x.2.2 with
    | some jr => T.accept jr.2 (fun i => a (finSumFinEquiv (Sum.inr i)))
    | none => True

/-- The coefficient row of the concatenated tester: the difference of the two interpolation rows
on the outer check, the Lemma 3.2 row on an inner test, and the zero row on the padding outcome
`Option.none`. -/
def concatTesterRow {Rand : Type*} [Fintype Rand]
    (R : Fin n → Line F m) (s : Finset F)
    (innerRow : Rand → Fin (innerQueryCount d') → F)
    (x : ConcatTesterRand R h d' Rand)
    (i : Fin (2 * s.card + innerQueryCount d')) : F :=
  match finSumFinEquiv.symm i with
  | Sum.inl oi => if x.1 then selfCorrectedOuterRow s oi else 0
  | Sum.inr ii =>
      if x.1 then 0
      else match x.2.2 with
        | some jr => innerRow jr.2 ii
        | none => 0

/-- The concatenated tester accepts exactly when its selected homogeneous coefficient row
annihilates the padded local view. -/
theorem concatTesterAccept_iff_sum_row
    {Rand : Type*} [Fintype Rand] {rejectRate : ℝ → ℝ}
    (R : Fin n → Line F m) (s : Finset F)
    (T : CodewordTester F (innerCode F h d').codewords
      (innerQueryCount d') Rand rejectRate)
    (innerRow : Rand → Fin (innerQueryCount d') → F)
    (hinnerRow : ∀ r a, T.accept r a ↔ ∑ i, innerRow r i * a i = 0)
    (x : ConcatTesterRand R h d' Rand)
    (a : Fin (2 * s.card + innerQueryCount d') → F) :
    concatTesterAccept R s T x a ↔
      ∑ i, concatTesterRow R s innerRow x i * a i = 0 := by
  rw [← Equiv.sum_comp finSumFinEquiv
    (fun i => concatTesterRow R s innerRow x i * a i)]
  rw [Fintype.sum_sum_type]
  by_cases hb : x.1
  · simp only [concatTesterAccept, hb, ↓reduceIte]
    rw [selfCorrectedOuterAccept_iff_sum_row]
    simp [concatTesterRow, hb]
  · simp only [concatTesterAccept, hb, ↓reduceIte]
    cases hjr : x.2.2 with
    | none => simp [concatTesterRow, hb, hjr]
    | some jr =>
        simpa [concatTesterAccept, concatTesterRow, hb, hjr] using
          (hinnerRow jr.2 (fun i => a (finSumFinEquiv (Sum.inr i))))

/-- The local view of the concatenated tester's query map is definitionally the outer or inner
local view, after the concatenated-coordinate reindexing. -/
theorem concatTesterAccept_localView_iff
    {Rand : Type*} [Fintype Rand] {rejectRate : ℝ → ℝ}
    (R : Fin n → Line F m) (s : Finset F)
    (T : CodewordTester F (innerCode F h d').codewords
      (innerQueryCount d') Rand rejectRate)
    (w : Fin (Fintype.card (Fin n × MlAssign F h d')) → F)
    (x : ConcatTesterRand R h d' Rand) :
    concatTesterAccept R s T x (fun i => w (concatTesterQuery R h d' s
        T x i)) ↔
      if x.1 then
        selfCorrectedOuterAccept s (fun i =>
          w (concatIndex F n h d' (selfCorrectedOuterQuery R h d' s x.2.1 i)))
      else
        match x.2.2 with
        | some jr => T.accept jr.2 (fun i =>
            w (concatIndex F n h d'
              (jr.1, (assignIdx F h d').symm (T.query jr.2 i))))
        | none => True := by
  cases hx : x.1 <;> cases hjr : x.2.2 <;>
    simp [concatTesterAccept, concatTesterQuery, hx, hjr]

omit [Fintype F] in
/-- **Self-correction of an outer-code value from the inner encoding**: the
value `q'(t)` needed by the outer test is footnote 7's entry of `𝒞'(q')`, and that entry is a
fixed linear combination of `d' + 1` other entries. Combining `eval_eq_mlEncode_coeffVec` with
`mlEncode_selfCorrect` gives the query rule the tester uses. -/
theorem outerValue_selfCorrect {d : ℕ} (hd : d + 1 = h ^ d')
    {q : Polynomial F} (hq : q.natDegree ≤ d) (b : MlAssign F h d') (t : F)
    {s : Finset F} (hs : d' < s.card) :
    q.eval t
      = ∑ u ∈ s, mlEncode (coeffVec h d' q) (powAssign h d' t + u • b)
          * (Lagrange.basis s id u).eval 0 := by
  have hlt : q.natDegree < h ^ d' := by omega
  rw [eval_eq_mlEncode_coeffVec hlt t]
  exact mlEncode_selfCorrect _ _ b hs

/-- Perfect completeness of the concatenated tester on the reindexed concatenated codeword set.
-/
theorem concatTester_complete
    {Rand : Type*} [Fintype Rand] {rejectRate : ℝ → ℝ}
    {d : ℕ} (hd : d + 1 = h ^ d') (R : Fin n → Line F m)
    (s : Finset F) (hs : d' < s.card)
    (T : CodewordTester F (innerCode F h d').codewords
      (innerQueryCount d') Rand rejectRate)
    (w : Fin (Fintype.card (Fin n × MlAssign F h d')) → F)
    (hw : w ∈ concatCodewordsFin hd R) (x : ConcatTesterRand R h d' Rand) :
    concatTesterAccept R s T x
      (fun i => w (concatTesterQuery R h d' s T x i)) := by
  classical
  change (fun y => w (concatIndex F n h d' y)) ∈ concatCodewords hd R at hw
  rcases hw with ⟨a, ha⟩
  rw [concatTesterAccept_localView_iff]
  by_cases hb : x.1
  · rw [ite_eq_left hb]
    apply (selfCorrectedOuterAccept_iff R
      (fun y => w (concatIndex F n h d' y)) s x.2.1).2
    have hwEq (y : Fin n × MlAssign F h d') :
        w (concatIndex F n h d' y) = mlEncode (symToMl hd (a.1 y.1)) y.2 := by
      exact congrFun ha.symm y
    have hself (jt : Fin n × F) (b : MlAssign F h d') :
        selfCorrectWord
            (fun y => w (concatIndex F n h d' (jt.1, y)))
            (powAssign h d' jt.2) b s = pointValue a.1 jt := by
      have hout := outerValue_selfCorrect hd (symPoly_natDegree_le (a.1 jt.1))
        b jt.2 hs
      rw [coeffVec_symPoly_eq_symToMl hd] at hout
      calc
        selfCorrectWord
            (fun y => w (concatIndex F n h d' (jt.1, y)))
            (powAssign h d' jt.2) b s =
            selfCorrectWord (mlEncode (symToMl hd (a.1 jt.1)))
              (powAssign h d' jt.2) b s := by
          apply congrArg (fun v => selfCorrectWord v (powAssign h d' jt.2) b s)
          funext y
          exact hwEq (jt.1, y)
        _ = (symPoly (a.1 jt.1)).eval jt.2 := hout.symm
        _ = pointValue a.1 jt := by simp [pointValue]
    rw [hself (pointFirstLeftEntry x.2.1.1) x.2.1.2.1,
      hself (pointFirstRightEntry x.2.1.1) x.2.1.2.2]
    have houter := pointFirstTruncTester_perfectCompleteness d R a.1 a.2 x.2.1.1
    exact (pointFirstTruncTester_accepts_iff d R a.1 x.2.1.1).mp houter
  · rw [ite_eq_right hb]
    cases hjr : x.2.2 with
    | none => trivial
    | some jr =>
        have hblock :
            (fun i : Fin (Fintype.card (MlAssign F h d')) =>
              w (concatIndex F n h d'
                (jr.1, (assignIdx F h d').symm i))) ∈
              (innerCode F h d').codewords := by
          refine ⟨fun i => symToMl hd (a.1 jr.1) ((digitEquiv h d').symm i), ?_⟩
          funext i
          have hi := congrFun ha.symm
            (jr.1, (assignIdx F h d').symm i)
          simpa [innerCode] using hi.symm
        exact T.completeness _ hblock jr.2

/-- **The query count of the concatenated-code test**: the inner-code test is
run on the inner encodings of the two intersecting lines (`2 · innerQueryCount d'` queries), and
the two outer values are obtained by self-correction (`d' + 1` queries each). -/
def concatQueryCount (d' : ℕ) : ℕ := 2 * innerQueryCount d' + 2 * (d' + 1)

/-- **"Thus, the concatenated code can be tested by making `O(d')` queries"**,
with the explicit constant. -/
theorem concatQueryCount_le (d' : ℕ) : concatQueryCount d' ≤ 12 * (d' + 1) := by
  unfold concatQueryCount innerQueryCount
  omega

set_option maxHeartbeats 800000 in
/-- The finite §3.3 concatenated tester with additive outer soundness. It mixes the
self-corrected outer check with one uniformly selected Lemma 3.2 inner test and has perfect
completeness on the reindexed concatenated codeword set. -/
theorem exists_concatCodewordTester_additive_linear
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h d' : ℕ) (hd' : 0 < d')
    (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F)
    {d m n : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s)
    {c γ : ℝ} (hc : 0 ≤ c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c γ) :
    ∃ (InnerRand : Type) (_ : Fintype InnerRand) (cConcat : ℝ), 0 < cConcat ∧
      ∃ T : CodewordTester F (concatCodewordsFin hd R)
          (2 * s.card + innerQueryCount d')
          (ConcatTesterRand R h d' InnerRand)
          (fun ε => cConcat * (c * ε - γ)),
        ∃ row : ConcatTesterRand R h d' InnerRand →
            Fin (2 * s.card + innerQueryCount d') → F,
          ∀ x a, T.accept x a ↔ ∑ i, row x i * a i = 0 := by
  classical
  obtain ⟨InnerRand, instInnerRand, cInner, hcInner, T, innerRow,
      hinnerRow, hweighted⟩ :=
    exists_innerTester_weighted_concatSoundness
      F h d' hd' hfield hd R hρ huncovered s hs hs0 hc hR
  letI : Fintype InnerRand := instInnerRand
  have hcoveredLower := coveredPoint_card_lower_of_uncoveredMass_le R huncovered
  have hcoveredReal : (0 : ℝ) < Fintype.card (CoveredPoint R) := by
    have hambient : (0 : ℝ) < Fintype.card (Fin m → F) := by
      exact_mod_cast Fintype.card_pos
    exact (mul_pos (sub_pos.mpr hρ) hambient).trans_le hcoveredLower
  have hcoveredNat : 0 < Fintype.card (CoveredPoint R) := by
    exact_mod_cast hcoveredReal
  letI : Nonempty (CoveredPoint R) := Fintype.card_pos_iff.mp hcoveredNat
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  letI : Nonempty (PointFirstTruncRand R) := inferInstance
  letI : Nonempty (MlAssign F h d') := ⟨0⟩
  letI : Nonempty (SelfCorrectedOuterRand R h d') := inferInstance
  let weight : ℝ := c + 2 * (s.card : ℝ) *
    ((n : ℝ) * Fintype.card F /
      ((1 - ρ) * Fintype.card (Fin m → F)))
  have hdenBase : 0 < (1 - ρ) * Fintype.card (Fin m → F) := by
    positivity
  have hratio :
      0 ≤ (n : ℝ) * Fintype.card F /
        ((1 - ρ) * Fintype.card (Fin m → F)) := by
    exact div_nonneg (by positivity) hdenBase.le
  have hweight : 0 ≤ weight := by
    dsimp only [weight]
    positivity
  let denom : ℝ := 2 * cInner + 4 * weight
  have hdenom : 0 < denom := by
    dsimp only [denom]
    nlinarith
  let cConcat : ℝ := cInner / denom
  have hcConcat : 0 < cConcat := div_pos hcInner hdenom
  let tester : CodewordTester F (concatCodewordsFin hd R)
      (2 * s.card + innerQueryCount d')
      (ConcatTesterRand R h d' InnerRand)
      (fun ε => cConcat * (c * ε - γ)) :=
    { query := concatTesterQuery R h d' s T
      accept := concatTesterAccept R s T
      completeness := by
        intro w hw x
        exact concatTester_complete hd R s hs T w hw x
      soundness := by
        intro w ε hε
        let wp : Fin n × MlAssign F h d' → F :=
          fun y => w (concatIndex F n h d' y)
        let Q : ℝ := Probability.avg (fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) (fun jt =>
            Probability.avgOn (markedAt R r.1) (fun jt' =>
              Probability.eventProb
                (fun b : MlAssign F h d' × MlAssign F h d' =>
                  selfCorrectWord (fun y => wp (jt.1, y))
                      (powAssign h d' jt.2) b.1 s ≠
                    selfCorrectWord (fun y => wp (jt'.1, y))
                      (powAssign h d' jt'.2) b.2 s))))
        let I : ℝ := Probability.avg (fun j : Fin n =>
          Probability.eventProb (fun r : InnerRand =>
            ¬ T.accept r (fun i =>
              wp (j, (assignIdx F h d').symm (T.query r i)))))
        let outerEvent : SelfCorrectedOuterRand R h d' → Prop := fun x =>
          ¬ selfCorrectedOuterAccept s
            (fun i => wp (selfCorrectedOuterQuery R h d' s x i))
        let innerEvent : Fin n × InnerRand → Prop := fun jr =>
          ¬ T.accept jr.2 (fun i =>
            wp (jr.1, (assignIdx F h d').symm (T.query jr.2 i)))
        let E₀ : SelfCorrectedOuterRand R h d' × Option (Fin n × InnerRand) → Prop :=
          fun z => outerEvent z.1
        let E₁ : SelfCorrectedOuterRand R h d' × Option (Fin n × InnerRand) → Prop :=
          fun z => match z.2 with
            | some jr => innerEvent jr
            | none => False
        let P : ℝ := Probability.eventProb (fun z :
            Bool × (SelfCorrectedOuterRand R h d' × Option (Fin n × InnerRand)) =>
          if z.1 then E₀ z.2 else E₁ z.2)
        have hreject :
            Probability.eventProb (fun x : ConcatTesterRand R h d' InnerRand =>
              ¬ concatTesterAccept R s T x
                (fun i => w (concatTesterQuery R h d' s T x i))) = P := by
          dsimp only [P]
          apply congrArg Probability.eventProb
          funext x
          apply propext
          rw [concatTesterAccept_localView_iff]
          by_cases hb : x.1
          · rw [ite_eq_left hb, ite_eq_left hb]
          · rw [ite_eq_right hb, ite_eq_right hb]
            cases hjr : x.2.2 <;> simp [E₁, innerEvent, hjr, wp]
        have houterProb : Probability.eventProb E₀ = Q := by
          calc
            Probability.eventProb E₀ = Probability.eventProb outerEvent := by
              rw [Probability.eventProb_prod_eq_avg_right]
              dsimp only [E₀]
              unfold Probability.eventProb
              apply congrArg Probability.avg
              funext x
              by_cases hx : outerEvent x
              · simp [hx, Probability.avg_const]
              · simp [hx, Probability.avg]
            _ = Q := by
              simpa only [outerEvent, Q, wp] using
                (selfCorrectedOuter_eventProb_eq R wp s)
        have hinnerProb : Probability.eventProb innerEvent = I := by
          simpa only [innerEvent, I] using
            (Probability.eventProb_prod_eq_avg_right
              (A := Fin n) (B := InnerRand) innerEvent)
        have hinnerOption :
            (1 / 2 : ℝ) * I ≤ Probability.eventProb E₁ := by
          let optionEvent : Option (Fin n × InnerRand) → Prop := fun z =>
            match z with
            | some jr => innerEvent jr
            | none => False
          have hoptionLower :
              (1 / 2 : ℝ) * I ≤ Probability.eventProb optionEvent := by
            rw [← hinnerProb]
            have hbase := eventProb_option_some_lower innerEvent
            exact hbase.trans_eq (by
              unfold Probability.eventProb
              apply congrArg Probability.avg
              funext z
              cases z <;> simp [optionEvent])
          have hproduct : Probability.eventProb E₁ = Probability.eventProb optionEvent := by
            rw [Probability.eventProb_prod_eq_avg_left]
            dsimp only [E₁]
            unfold Probability.eventProb
            apply congrArg Probability.avg
            funext z
            cases z with
            | none => simp [optionEvent, Probability.avg]
            | some jr =>
                by_cases hjr : innerEvent jr
                · simp [optionEvent, hjr, Probability.avg_const]
                · simp [optionEvent, hjr, Probability.avg]
          calc
            (1 / 2 : ℝ) * I ≤ Probability.eventProb optionEvent := hoptionLower
            _ = Probability.eventProb E₁ := hproduct.symm
        have hhalfQ : (1 / 2 : ℝ) * Q ≤ P := by
          have hb := lemma32_bool_branch_lower E₀ E₁
          simpa only [houterProb, P] using hb
        have hquarterI : (1 / 4 : ℝ) * I ≤ P := by
          have hb := lemma32_bool_branch_lower_right E₀ E₁
          calc
            (1 / 4 : ℝ) * I = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * I) := by ring
            _ ≤ (1 / 2 : ℝ) * Probability.eventProb E₁ :=
              mul_le_mul_of_nonneg_left hinnerOption (by norm_num)
            _ ≤ P := by simpa only [P] using hb
        have hQ : Q ≤ 2 * P := by nlinarith
        have hI : I ≤ 4 * P := by nlinarith
        have hweighted' :
            cInner *
                (c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) wp - γ) ≤
              cInner * Q + weight * I := by
          simpa only [Q, I, weight, wp] using hweighted wp
        have hεprod :
            ε ≤ PCP.RobustLTC.distanceToCode (concatCodewords hd R) wp := by
          rw [← distanceToCode_concatCodewordsFin_eq hd R]
          exact hε
        have hscaledDistance :
            cInner * (c * ε - γ) ≤
              cInner *
                (c * PCP.RobustLTC.distanceToCode (concatCodewords hd R) wp - γ) := by
          apply mul_le_mul_of_nonneg_left _ hcInner.le
          exact sub_le_sub_right (mul_le_mul_of_nonneg_left hεprod hc) γ
        have hweightedε :
            cInner * (c * ε - γ) ≤ cInner * Q + weight * I :=
          hscaledDistance.trans hweighted'
        have hpaid : cInner * Q + weight * I ≤ denom * P := by
          calc
            cInner * Q + weight * I ≤
                cInner * (2 * P) + weight * (4 * P) :=
              add_le_add
                (mul_le_mul_of_nonneg_left hQ hcInner.le)
                (mul_le_mul_of_nonneg_left hI hweight)
            _ = denom * P := by
              dsimp only [denom]
              ring
        have hnormalized : cConcat * (c * ε - γ) ≤ P := by
          dsimp only [cConcat]
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ hdenom).2
          calc
            cInner * (c * ε - γ) ≤ denom * P := hweightedε.trans hpaid
            _ = P * denom := by ring
        calc
          cConcat * (c * ε - γ) ≤ P := hnormalized
          _ = Probability.eventProb (fun x : ConcatTesterRand R h d' InnerRand =>
              ¬ concatTesterAccept R s T x
                (fun i => w (concatTesterQuery R h d' s T x i))) := hreject.symm }
  refine ⟨InnerRand, inferInstance, cConcat, hcConcat, tester,
    concatTesterRow R s innerRow, ?_⟩
  intro x a
  exact concatTesterAccept_iff_sum_row R s T innerRow hinnerRow x a

/-- `exists_concatCodewordTester_additive_linear` without the linear check rows: a
`CodewordTester` for the concatenated code with additive soundness. -/
theorem exists_concatCodewordTester_additive
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h d' : ℕ) (hd' : 0 < d')
    (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F)
    {d m n : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    (s : Finset F) (hs : d' < s.card) (hs0 : 0 ∉ s)
    {c γ : ℝ} (hc : 0 ≤ c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c γ) :
    ∃ (InnerRand : Type) (_ : Fintype InnerRand) (cConcat : ℝ), 0 < cConcat ∧
      Nonempty (CodewordTester F (concatCodewordsFin hd R)
        (2 * s.card + innerQueryCount d')
        (ConcatTesterRand R h d' InnerRand)
        (fun ε => cConcat * (c * ε - γ))) := by
  obtain ⟨InnerRand, instInnerRand, cConcat, hcConcat, T, _row, _hrow⟩ :=
    exists_concatCodewordTester_additive_linear F h d' hd' hfield hd R hρ huncovered
      s hs hs0 hc hR
  exact ⟨InnerRand, instInnerRand, cConcat, hcConcat, ⟨T⟩⟩

/-- The field-size regime of Lemma 3.2 contains `d'+1` distinct nonzero interpolation points. -/
theorem exists_nonzeroInterpolationSet
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d' : ℕ) (hd' : 0 < d')
    (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F) :
    ∃ s : Finset F, s.card = d' + 1 ∧ 0 ∉ s := by
  have hsmall : d' + 2 ≤ 100000 * (d' + 1) ^ 3 := by
    nlinarith [Nat.zero_le (d' ^ 2), Nat.zero_le (d' ^ 3)]
  have hcard : d' + 2 ≤ Fintype.card F := hsmall.trans hfield
  let pool : Finset F := Finset.univ.erase 0
  have hpool : pool.card = Fintype.card F - 1 := by
    simp [pool, Finset.card_erase_of_mem]
  have hle : d' + 1 ≤ pool.card := by
    rw [hpool]
    omega
  obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨s, hsCard, ?_⟩
  intro hzero
  have := hsSub hzero
  simp [pool] at this

/-- The one-inner-test alternative uses no more queries than the paper's literal two-inner-test
count, and hence inherits its explicit linear bound. -/
theorem alternativeConcatQueryCount_le (d' : ℕ) :
    2 * (d' + 1) + innerQueryCount d' ≤ concatQueryCount d' := by
  unfold concatQueryCount
  omega

/-- The additive concatenated tester with the interpolation set chosen internally and the exact
`2(d'+1)+innerQueryCount` query count of the one-inner-test alternative. -/
theorem exists_concatCodewordTester_additive_linear_paperQueries
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h d' : ℕ) (hd' : 0 < d')
    (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F)
    {d m n : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    {c γ : ℝ} (hc : 0 ≤ c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c γ) :
    ∃ s : Finset F, s.card = d' + 1 ∧ 0 ∉ s ∧
      ∃ (InnerRand : Type) (_ : Fintype InnerRand) (cConcat : ℝ), 0 < cConcat ∧
        ∃ T : CodewordTester F (concatCodewordsFin hd R)
            (2 * s.card + innerQueryCount d')
            (ConcatTesterRand R h d' InnerRand)
            (fun ε => cConcat * (c * ε - γ)),
          ∃ row : ConcatTesterRand R h d' InnerRand →
              Fin (2 * s.card + innerQueryCount d') → F,
            ∀ x a, T.accept x a ↔ ∑ i, row x i * a i = 0 := by
  obtain ⟨s, hsCard, hs0⟩ := exists_nonzeroInterpolationSet F d' hd' hfield
  have hs : d' < s.card := by omega
  exact ⟨s, hsCard, hs0,
    exists_concatCodewordTester_additive_linear F h d' hd' hfield hd R hρ huncovered
      s hs hs0 hc hR⟩

/-- `exists_concatCodewordTester_additive_linear_paperQueries` without the linear check rows. -/
theorem exists_concatCodewordTester_additive_paperQueries
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h d' : ℕ) (hd' : 0 < d')
    (hfield : 100000 * (d' + 1) ^ 3 ≤ Fintype.card F)
    {d m n : ℕ} (hd : d + 1 = h ^ d')
    (R : Fin n → Line F m) {ρ : ℝ} (hρ : ρ < 1)
    (huncovered : Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ)
    {c γ : ℝ} (hc : 0 ≤ c)
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) c γ) :
    ∃ (InnerRand : Type) (_ : Fintype InnerRand) (cConcat : ℝ), 0 < cConcat ∧
      Nonempty (CodewordTester F (concatCode hd R).codewords
        (2 * (d' + 1) + innerQueryCount d')
        (ConcatTesterRand R h d' InnerRand)
        (fun ε => cConcat * (c * ε - γ))) := by
  obtain ⟨s, hsCard, hs0⟩ := exists_nonzeroInterpolationSet F d' hd' hfield
  have hs : d' < s.card := by omega
  simpa only [hsCard, concatCode_codewords_eq] using
    (exists_concatCodewordTester_additive F h d' hd' hfield hd R hρ huncovered
      s hs hs0 hc hR)

/-- **Footnote 6**: the total-degree test contributes the `d' + 2` summand of
`innerQueryCount`, and GS conjecture it can be dropped — "we conjecture that the codeword test
operates well also without employing the total-degree test, but the augmented codeword test is
certainly easier to analyze". The linearity checks alone use `3d'` queries. -/
theorem innerQueryCount_eq (d' : ℕ) : innerQueryCount d' = 3 * d' + (d' + 2) := by
  unfold innerQueryCount
  omega

end

end
end PCP.GoldreichSudan
