import Mathlib

open scoped BigOperators

namespace Hardness.FourToOne

namespace Numbering

/-! ## §3  Explicit numberings, and why `Fintype.equivFin` may not appear in a reduction's target

A reduction's *output* is a bit string, so every choice made in the target instance has to be a
choice the machine can reproduce.  `Fintype.equivFin` cannot: it is

  `(Fintype.truncEquivFin α).out`,

and `Trunc.out` is `Classical.choice`.  `#print axioms Fintype.equivFin` reports
`Classical.choice`, and nothing in the library pins down *which* bijection it names: `Trunc` is a
subsingleton, so `Trunc.out (Trunc.mk e) = e` is not provable.  A target instance defined by
`H.map (Fintype.equivFin _)` therefore has an unprovable, not merely unproved,
`Complexity.FP` obligation: no program can be shown to emit it, because there is no equation
saying what it should emit.

This is the same class of defect as an `Exists.choose` in a construction, and it is avoided the
same way.  `Hardness.FourToOne.AppendixA.projOf` takes the *least* related label rather than an
`Exists.choose`, so its value is specified everywhere and a machine can recompute it from the
constraint table.

The fix costs nothing, because `GapReducesPoly` quantifies the target instance existentially and
the transport lemmas (`isTwoColorable_map`, `noCase_map`) hold for *any* equivalence: relabel
along an explicit mixed-radix numbering instead.  The two equivalences below are the pieces every
such numbering needs. -/

/-- **A finite set is its own indicator.**  `Finset α ≃ (α → Bool)`, explicitly — the first step
of any machine-implementable numbering of a powerset. -/
def finsetEquivBoolFun (α : Type*) [Fintype α] [DecidableEq α] : Finset α ≃ (α → Bool) where
  toFun s a := decide (a ∈ s)
  invFun f := Finset.univ.filter fun a => f a = true
  left_inv s := by ext a; simp
  right_inv f := by funext a; simp

/-- **Mixed-radix numbering of a vector over a two-part alphabet.**
`(Fin d → Fin p ⊕ Fin q) ≃ Fin ((p+q)^d)`: reindex each coordinate by `finSumFinEquiv`, then read
the `d` digits in base `p+q`.  Both halves are computable, so a program can implement it with
`d` divmods. -/
def sumVecEquiv (p q d : ℕ) : (Fin d → Fin p ⊕ Fin q) ≃ Fin ((p + q) ^ d) :=
  (Equiv.arrowCongr (Equiv.refl (Fin d)) finSumFinEquiv).trans finFunctionFinEquiv

/-- **Numbering a powerset of a mixed-radix vector space**:
`Finset (Fin d → Fin p ⊕ Fin q) ≃ Fin (2 ^ ((p+q)^d))`, by indicator then base-two digits. -/
def sumVecFinsetEquiv (p q d : ℕ) :
    Finset (Fin d → Fin p ⊕ Fin q) ≃ Fin (2 ^ ((p + q) ^ d)) :=
  (finsetEquivBoolFun _).trans
    ((Equiv.arrowCongr (sumVecEquiv p q d) finTwoEquiv.symm).trans finFunctionFinEquiv)

end Numbering

namespace TableFill

/-- A bounded `∀`: the count reaches `m` exactly when every index contributed. -/
theorem count_eq_card_iff {m : ℕ} {val : ℕ → ℕ} (hval : ∀ i, i < m → val i ≤ 1) :
    (∑ i ∈ Finset.range m, val i) = m ↔ ∀ i, i < m → val i = 1 := by
  constructor
  · intro h i hi
    by_contra hne
    have h0 : val i = 0 := by have := hval i hi; omega
    have hlt : (∑ j ∈ Finset.range m, val j) < m := by
      calc (∑ j ∈ Finset.range m, val j)
          = ∑ j ∈ Finset.range m, val j := rfl
        _ < ∑ _j ∈ Finset.range m, 1 := by
            refine Finset.sum_lt_sum (fun j hj => hval j (Finset.mem_range.1 hj))
              ⟨i, Finset.mem_range.2 hi, by omega⟩
        _ = m := by simp
    omega
  · intro h
    rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.1 hi))]
    simp

/-- A bounded `∃`: the count is nonzero exactly when some index contributed. -/
theorem count_ne_zero_iff {m : ℕ} {val : ℕ → ℕ} :
    (∑ i ∈ Finset.range m, val i) ≠ 0 ↔ ∃ i, i < m ∧ val i ≠ 0 := by
  rw [ne_eq, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_range, not_forall, exists_prop]

/-- The `i`-th base-`b` digit of `v`, little-endian — the Lean model of one iteration's worth of
repeated division. -/
def digit (b v i : ℕ) : ℕ := v / b ^ i % b

@[simp] theorem digit_zero (b v : ℕ) : digit b v 0 = v % b := by simp [digit]

/-- The recurrence the loop runs on: peeling one digit is dividing by the radix. -/
theorem digit_succ (b v i : ℕ) : digit b v (i + 1) = digit b (v / b) i := by
  simp only [digit, pow_succ, Nat.div_div_eq_div_mul]
  rw [mul_comm (b ^ i) b, ← Nat.div_div_eq_div_mul]

theorem digit_lt {b : ℕ} (hb : 0 < b) (v i : ℕ) : digit b v i < b :=
  Nat.mod_lt _ hb

/-- **The decoder's specification.**  The `i`-th coordinate of the vector a flat index names is
the `i`-th base-`(p+q)` digit of that index, read through `finSumFinEquiv`.  This is what the
repeated-division loop has to produce. -/
theorem sumVecEquiv_symm_digit (p q d : ℕ) (x : Fin ((p + q) ^ d)) (i : Fin d) :
    (finSumFinEquiv ((Numbering.sumVecEquiv p q d).symm x i) : ℕ)
      = digit (p + q) (x : ℕ) (i : ℕ) := by
  have h : (Numbering.sumVecEquiv p q d).symm x i
      = finSumFinEquiv.symm (finFunctionFinEquiv.symm x i) := rfl
  rw [h, Equiv.apply_symm_apply, digit]
  exact finFunctionFinEquiv_symm_apply_val x i

/-- The bit `inLayerBody` computes at coordinate `k`: below the layer we want a right entry
(`p ≤ digit`), at or above it a left entry (`digit < p`). -/
def inLayerVal (p i : ℕ) (cell : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k + 1 < i then (if p ≤ cell k then 1 else 0) else (if cell k < p then 1 else 0)

theorem inLayerVal_le_one (p i : ℕ) (cell : ℕ → ℕ) (k : ℕ) : inLayerVal p i cell k ≤ 1 := by
  unfold inLayerVal; split <;> split <;> omega

/-- The bit `agreeBody` computes: agreement outside the window, and `1` inside it. -/
def agreeVal (i j : ℕ) (cellV cellW : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k + 1 < i ∨ j ≤ k + 1 then (if cellV k = cellW k then 1 else 0) else 1

theorem agreeVal_le_one (i j : ℕ) (cellV cellW : ℕ → ℕ) (k : ℕ) :
    agreeVal i j cellV cellW k ≤ 1 := by
  unfold agreeVal; split <;> [split; skip] <;> omega

end TableFill

namespace Numbering

/-! ## §10  The four free clauses of `IsHEdge`

Four of `IsHEdge`'s clauses compare *components* of two vertices: same layer, earlier layer, same
blown-up vertex, different subset.  They read like quantifiers over coordinates or over the
alphabet, and they are not: because the numbering is mixed-radix and its components are
*equivalences*, equality of the objects is equality of their codes, and the codes are two
divisions away from the flat index.

The explicit numbering from §3 supplies division-and-remainder formulas for extracting
and comparing component codes. `Fintype.equivFin` chooses a bijection without specifying
such computable coordinate formulas.

The whole thing rests on one convention, and it holds by `rfl`:
`finProdFinEquiv.symm k = (k / n, k % n)`. -/

/-- The mixed-radix numbering of a layer index together with two numbered components.
`Hardness.FourToOne.AppendixA.hVertexNumbering` is this, composed with a cast. -/
def tripleNum {α β : Type*} (L : ℕ) {A B : ℕ} (E₁ : α ≃ Fin A) (E₂ : β ≃ Fin B) :
    Fin L × α × β ≃ Fin (L * (A * B)) :=
  ((Equiv.refl (Fin L)).prodCongr (E₁.prodCongr E₂)).trans
    (((Equiv.refl (Fin L)).prodCongr finProdFinEquiv).trans finProdFinEquiv)

variable {α β : Type*} {L A B : ℕ} (E₁ : α ≃ Fin A) (E₂ : β ≃ Fin B)

/-- `finProdFinEquiv.symm` is division with remainder — by `rfl`, which is what makes every
field lemma below free. -/
theorem finProdFinEquiv_symm_val (m n : ℕ) (k : Fin (m * n)) :
    ((finProdFinEquiv.symm k).1 : ℕ) = (k : ℕ) / n ∧
      ((finProdFinEquiv.symm k).2 : ℕ) = (k : ℕ) % n :=
  ⟨rfl, rfl⟩

@[simp] theorem tripleNum_symm_layer (k : Fin (L * (A * B))) :
    (((tripleNum L E₁ E₂).symm k).1 : ℕ) = (k : ℕ) / (A * B) := rfl

@[simp] theorem tripleNum_symm_left (k : Fin (L * (A * B))) :
    ((E₁ ((tripleNum L E₁ E₂).symm k).2.1 : Fin A) : ℕ) = (k : ℕ) % (A * B) / B := by
  simp [tripleNum]

@[simp] theorem tripleNum_symm_right (k : Fin (L * (A * B))) :
    ((E₂ ((tripleNum L E₁ E₂).symm k).2.2 : Fin B) : ℕ) = (k : ℕ) % (A * B) % B := by
  simp [tripleNum]

/-! ### The four clauses, as integer comparisons on packed codes -/

/-- **Same layer.** -/
theorem tripleNum_layer_eq (k₁ k₂ : Fin (L * (A * B))) :
    ((tripleNum L E₁ E₂).symm k₁).1 = ((tripleNum L E₁ E₂).symm k₂).1 ↔
      (k₁ : ℕ) / (A * B) = (k₂ : ℕ) / (A * B) := by
  rw [Fin.ext_iff, tripleNum_symm_layer, tripleNum_symm_layer]

/-- **Strictly earlier layer.** -/
theorem tripleNum_layer_lt (k₁ k₂ : Fin (L * (A * B))) :
    (((tripleNum L E₁ E₂).symm k₁).1 : ℕ) < (((tripleNum L E₁ E₂).symm k₂).1 : ℕ) ↔
      (k₁ : ℕ) / (A * B) < (k₂ : ℕ) / (A * B) := by
  rw [tripleNum_symm_layer, tripleNum_symm_layer]

/-- **Same blown-up vertex.**  No quantifier over coordinates: the component is an equivalence,
so the objects agree exactly when their codes do. -/
theorem tripleNum_left_eq (k₁ k₂ : Fin (L * (A * B))) :
    ((tripleNum L E₁ E₂).symm k₁).2.1 = ((tripleNum L E₁ E₂).symm k₂).2.1 ↔
      (k₁ : ℕ) % (A * B) / B = (k₂ : ℕ) % (A * B) / B := by
  rw [← tripleNum_symm_left E₁ E₂, ← tripleNum_symm_left E₁ E₂, ← Fin.ext_iff,
    EmbeddingLike.apply_eq_iff_eq]

/-- **Different subset.**  Likewise: no quantifier over the alphabet. -/
theorem tripleNum_right_ne (k₁ k₂ : Fin (L * (A * B))) :
    ((tripleNum L E₁ E₂).symm k₁).2.2 ≠ ((tripleNum L E₁ E₂).symm k₂).2.2 ↔
      (k₁ : ℕ) % (A * B) % B ≠ (k₂ : ℕ) % (A * B) % B := by
  rw [ne_eq, ne_eq, ← tripleNum_symm_right E₁ E₂, ← tripleNum_symm_right E₁ E₂, ← Fin.ext_iff,
    EmbeddingLike.apply_eq_iff_eq]

/-! ### §11  The `ℓ-1` clauses: a coordinate test is one comparison

`InLayer` and `LayerEdge` quantify over the `ℓ-1` coordinates of a blown-up vertex, and each
coordinate condition is `(v s).isLeft` or `(v s).isRight`.  Under the numbering a coordinate *is*
its digit, and `finSumFinEquiv` puts the left summand first, so those two conditions are the
single comparisons `digit < p` and `p ≤ digit`.

So an `ℓ-1` clause is `digitsCmd` once, then `count_measured` at `m = ℓ-1` with a body that reads
one cell and compares — **no nested loop and no `guarded`**, which is what makes this tier cheap
relative to the alphabet tier. -/

theorem finSumFinEquiv_symm_isLeft {m n : ℕ} (k : Fin (m + n)) :
    (finSumFinEquiv.symm k).isLeft = true ↔ (k : ℕ) < m := by
  rcases h : finSumFinEquiv.symm k with a | b
  · simp only [Sum.isLeft, true_iff]
    have hk : k = finSumFinEquiv (Sum.inl a) := by rw [← h]; simp
    rw [hk, finSumFinEquiv_apply_left]
    exact a.isLt
  · simp only [Sum.isLeft]
    have hk : k = finSumFinEquiv (Sum.inr b) := by rw [← h]; simp
    rw [hk, finSumFinEquiv_apply_right]
    simp

theorem finSumFinEquiv_symm_isRight {m n : ℕ} (k : Fin (m + n)) :
    (finSumFinEquiv.symm k).isRight = true ↔ m ≤ (k : ℕ) := by
  rcases h : finSumFinEquiv.symm k with a | b
  · simp only [Sum.isRight]
    have hk : k = finSumFinEquiv (Sum.inl a) := by rw [← h]; simp
    rw [hk, finSumFinEquiv_apply_left]
    simp
  · simp only [Sum.isRight, true_iff]
    have hk : k = finSumFinEquiv (Sum.inr b) := by rw [← h]; simp
    rw [hk, finSumFinEquiv_apply_right]
    simp

/-- **The coordinate test, as the machine runs it.**  Coordinate `i` of the vector a flat index
names lies in the left summand exactly when its `i`-th base-`(p+q)` digit is below `p`. -/
theorem sumVecEquiv_symm_isLeft (p q d : ℕ) (x : Fin ((p + q) ^ d)) (i : Fin d) :
    ((sumVecEquiv p q d).symm x i).isLeft = true ↔ TableFill.digit (p + q) (x : ℕ) (i : ℕ) < p := by
  have h : (sumVecEquiv p q d).symm x i
      = finSumFinEquiv.symm (finFunctionFinEquiv.symm x i) := rfl
  rw [h, finSumFinEquiv_symm_isLeft]
  rw [show ((finFunctionFinEquiv.symm x i : Fin (p + q)) : ℕ)
      = TableFill.digit (p + q) (x : ℕ) (i : ℕ) from finFunctionFinEquiv_symm_apply_val x i]

theorem sumVecEquiv_symm_isRight (p q d : ℕ) (x : Fin ((p + q) ^ d)) (i : Fin d) :
    ((sumVecEquiv p q d).symm x i).isRight = true ↔
      p ≤ TableFill.digit (p + q) (x : ℕ) (i : ℕ) := by
  have h : (sumVecEquiv p q d).symm x i
      = finSumFinEquiv.symm (finFunctionFinEquiv.symm x i) := rfl
  rw [h, finSumFinEquiv_symm_isRight]
  rw [show ((finFunctionFinEquiv.symm x i : Fin (p + q)) : ℕ)
      = TableFill.digit (p + q) (x : ℕ) (i : ℕ) from finFunctionFinEquiv_symm_apply_val x i]

/-- When a coordinate decodes to a *left* entry, that entry's index is the digit. -/
theorem sumVecEquiv_symm_inl_val {p q d : ℕ} {x : Fin ((p + q) ^ d)} {i : Fin d} {a : Fin p}
    (h : (sumVecEquiv p q d).symm x i = Sum.inl a) :
    (a : ℕ) = TableFill.digit (p + q) (x : ℕ) (i : ℕ) := by
  have hx : (sumVecEquiv p q d).symm x i
      = finSumFinEquiv.symm (finFunctionFinEquiv.symm x i) := rfl
  rw [hx] at h
  have h' : finFunctionFinEquiv.symm x i = finSumFinEquiv (Sum.inl a) := by
    rw [← h]; simp
  simp only [TableFill.digit]
  rw [← finFunctionFinEquiv_symm_apply_val x i, h', finSumFinEquiv_apply_left]
  simp

/-- When a coordinate decodes to a *right* entry, the digit is `p` plus that entry's index. -/
theorem sumVecEquiv_symm_inr_val {p q d : ℕ} {x : Fin ((p + q) ^ d)} {i : Fin d} {b : Fin q}
    (h : (sumVecEquiv p q d).symm x i = Sum.inr b) :
    p + (b : ℕ) = TableFill.digit (p + q) (x : ℕ) (i : ℕ) := by
  have hx : (sumVecEquiv p q d).symm x i
      = finSumFinEquiv.symm (finFunctionFinEquiv.symm x i) := rfl
  rw [hx] at h
  have h' : finFunctionFinEquiv.symm x i = finSumFinEquiv (Sum.inr b) := by
    rw [← h]; simp
  simp only [TableFill.digit]
  rw [← finFunctionFinEquiv_symm_apply_val x i, h', finSumFinEquiv_apply_right]
  simp

/-- **Agreement at a coordinate is agreement of digits.**  The coordinate decoding is a
composite of two equivalences, so two vectors share coordinate `i` exactly when they share its
digit — which is what `TableFill.agreeCompare` tests. -/
theorem sumVecEquiv_symm_coord_eq (p q d : ℕ) (x y : Fin ((p + q) ^ d)) (i : Fin d) :
    (sumVecEquiv p q d).symm x i = (sumVecEquiv p q d).symm y i ↔
      TableFill.digit (p + q) (x : ℕ) (i : ℕ) = TableFill.digit (p + q) (y : ℕ) (i : ℕ) := by
  have hx : (sumVecEquiv p q d).symm x i
      = finSumFinEquiv.symm (finFunctionFinEquiv.symm x i) := rfl
  have hy : (sumVecEquiv p q d).symm y i
      = finSumFinEquiv.symm (finFunctionFinEquiv.symm y i) := rfl
  rw [hx, hy, Equiv.apply_eq_iff_eq, Fin.ext_iff,
    show ((finFunctionFinEquiv.symm x i : Fin (p + q)) : ℕ)
      = TableFill.digit (p + q) (x : ℕ) (i : ℕ) from finFunctionFinEquiv_symm_apply_val x i,
    show ((finFunctionFinEquiv.symm y i : Fin (p + q)) : ℕ)
      = TableFill.digit (p + q) (y : ℕ) (i : ℕ) from finFunctionFinEquiv_symm_apply_val y i]

/-! ### §12  The alphabet tier: `K` is compile-time, so the subset is a base-two `digitsCmd`

`hyperVertexConst c u = 2c² · 2^((7^u + 2^u)^(2c²-1))`, so the alphabet size

  `K = (sA + sB)^(ℓ-1) = (7^u + 2^u)^(2c²-1)`

depends **only on `c` and `u`** — exactly like `ℓ-1`.  That is what the guard
`G.sA = 7^u ∧ G.sB = 2^u` buys, and it is the reason the reduction is polynomial: without it
`sA + sB` would be instance data, `2^K` would be superpolynomial in the input, and the vertex count
`ℓ · (nA+nB)^(ℓ-1) · 2^K` would not be polynomial at all.

Two consequences for the machine, and the second is the one that saves work:

1. The alphabet tier is **straight-line**, not a loop with a running weight — the same reason §7's
   decoder is.  A loop over `σ` would have to carry `2^σ` across iterations, and since `divmodCmd`
   clobbers `R₅`–`R₁₀` that weight would have to live in a scratch cell and be *halved* each
   iteration (`forDown` counts down), costing a division per step just to maintain it.
2. Therefore **no new extractor is needed**: `digitsCmd K addr` at radix `R₂ = 2` writes the `K`
   bits of a subset code to `R addr … R (addr + K - 1)`, and `digitsCmd_spec` already proves it.
   `bitOf v (2^i) = digit 2 v i` (§9) is the dictionary.

`bitTestCmd` (§9) keeps its role — one bit on demand, where a nest is already three levels deep and
a `K`-cell window per operand would be the wrong trade — but a whole alphabet *clause* is a `count`
over a bit window, reusing §5 rather than `guarded`-ing a division inside the loop. -/

/-- **A subset's code, digit by digit.**  Bit `i` of the code of `S` says whether the element
numbered `i` belongs to `S`. -/
theorem sumVecFinsetEquiv_digit (p q d : ℕ) (S : Finset (Fin d → Fin p ⊕ Fin q))
    (i : Fin ((p + q) ^ d)) :
    TableFill.digit 2 ((sumVecFinsetEquiv p q d S : ℕ)) (i : ℕ)
      = if (sumVecEquiv p q d).symm i ∈ S then 1 else 0 := by
  classical
  simp only [TableFill.digit]
  rw [← finFunctionFinEquiv_symm_apply_val (sumVecFinsetEquiv p q d S) i]
  have h : finFunctionFinEquiv.symm (sumVecFinsetEquiv p q d S) i
      = finTwoEquiv.symm (decide ((sumVecEquiv p q d).symm i ∈ S)) := by
    simp only [sumVecFinsetEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.arrowCongr_apply, finsetEquivBoolFun, Equiv.coe_fn_mk, Function.comp_apply]
  rw [h]
  by_cases hm : (sumVecEquiv p q d).symm i ∈ S <;> simp [hm] <;> rfl

/-- **Membership is a bit of the code.**  The form the machine uses: `σ ∈ S` iff bit number
`sumVecEquiv σ` of `S`'s code is set. -/
theorem sumVecFinsetEquiv_mem_iff (p q d : ℕ) (S : Finset (Fin d → Fin p ⊕ Fin q))
    (σ : Fin d → Fin p ⊕ Fin q) :
    σ ∈ S ↔
      TableFill.digit 2 ((sumVecFinsetEquiv p q d S : ℕ)) ((sumVecEquiv p q d σ : ℕ)) = 1 := by
  classical
  rw [sumVecFinsetEquiv_digit, Equiv.symm_apply_apply]
  by_cases hm : σ ∈ S <;> simp [hm]

/-- **The forward digit law.**  The `i`-th digit of a vector's *code* is the code of its `i`-th
coordinate — the companion of `sumVecEquiv_symm_digit`, and the fact that makes the final clause
two levels rather than three.

`layerProj` acts coordinatewise, so by this lemma the map it induces on codes is **digitwise**:
digit `i` of the image depends only on digit `i` of the argument (and on `v i`, `v' i`, `i`).  A
machine therefore never has to decode a label vector to push it through `layerProj` — it maps
digits, which is one pass over `ℓ-1` cells rather than a nested decode-and-re-encode. -/
theorem sumVecEquiv_apply_digit (p q d : ℕ) (f : Fin d → Fin p ⊕ Fin q) (i : Fin d) :
    TableFill.digit (p + q) ((sumVecEquiv p q d f : ℕ)) (i : ℕ)
      = ((finSumFinEquiv (f i) : Fin (p + q)) : ℕ) := by
  have hcode : sumVecEquiv p q d f = finFunctionFinEquiv (fun j => finSumFinEquiv (f j)) := rfl
  simp only [TableFill.digit]
  rw [← finFunctionFinEquiv_symm_apply_val (sumVecEquiv p q d f) i, hcode,
    Equiv.symm_apply_apply]

/-- **Codes are determined by their digits.**  So a machine that has produced the right digit in
every cell has produced the right code, which is what lets the image table be filled digitwise and
then used as an index. -/
theorem sumVecEquiv_ext_digit {p q d : ℕ} {x y : Fin ((p + q) ^ d)}
    (h : ∀ i : Fin d, TableFill.digit (p + q) (x : ℕ) (i : ℕ)
      = TableFill.digit (p + q) (y : ℕ) (i : ℕ)) : x = y := by
  have hx : (sumVecEquiv p q d).symm x = (sumVecEquiv p q d).symm y := by
    funext i
    have hxi : (sumVecEquiv p q d).symm x i
        = finSumFinEquiv.symm (finFunctionFinEquiv.symm x i) := rfl
    have hyi : (sumVecEquiv p q d).symm y i
        = finSumFinEquiv.symm (finFunctionFinEquiv.symm y i) := rfl
    rw [hxi, hyi]
    congr 1
    refine Fin.ext ?_
    rw [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_symm_apply_val]
    exact h i
  exact (sumVecEquiv p q d).symm.injective hx

/-! ### The three alphabet clauses, as counts over the bit window -/

/-- **The cardinality clause.**  The count of set bits over the whole alphabet *is* the
cardinality, so `S.card = rAt …` needs no body work beyond reading the bit. -/
theorem card_eq_sum_digit (p q d : ℕ) (S : Finset (Fin d → Fin p ⊕ Fin q)) :
    S.card = ∑ t ∈ Finset.range ((p + q) ^ d),
      TableFill.digit 2 ((sumVecFinsetEquiv p q d S : ℕ)) t := by
  classical
  rw [← Fin.sum_univ_eq_sum_range
    (fun t => TableFill.digit 2 ((sumVecFinsetEquiv p q d S : ℕ)) t) ((p + q) ^ d),
    Finset.sum_congr rfl (fun t _ => sumVecFinsetEquiv_digit p q d S t),
    Equiv.sum_comp (sumVecEquiv p q d).symm (fun v => if v ∈ S then 1 else 0)]
  simp

/-- **The containment clause.**  `S ⊆ T` iff every one of `S`'s bits is dominated by `T`'s. -/
theorem subset_iff_count (p q d : ℕ) (S T : Finset (Fin d → Fin p ⊕ Fin q)) :
    S ⊆ T ↔ (∑ t ∈ Finset.range ((p + q) ^ d),
      (if TableFill.digit 2 ((sumVecFinsetEquiv p q d S : ℕ)) t
          ≤ TableFill.digit 2 ((sumVecFinsetEquiv p q d T : ℕ)) t then 1 else 0))
        = (p + q) ^ d := by
  classical
  rw [TableFill.count_eq_card_iff (fun _ _ => by split <;> omega)]
  constructor
  · intro h t ht
    have hS := sumVecFinsetEquiv_digit p q d S ⟨t, ht⟩
    have hT := sumVecFinsetEquiv_digit p q d T ⟨t, ht⟩
    simp only [Fin.val_mk] at hS hT
    rw [hS, hT]
    by_cases hm : (sumVecEquiv p q d).symm ⟨t, ht⟩ ∈ S
    · rw [if_pos hm, if_pos (h hm)]
      simp
    · rw [if_neg hm]
      split <;> simp
  · intro h σ hσ
    have hk := h ((sumVecEquiv p q d σ : ℕ)) (sumVecEquiv p q d σ).isLt
    have hS := sumVecFinsetEquiv_digit p q d S (sumVecEquiv p q d σ)
    have hT := sumVecFinsetEquiv_digit p q d T (sumVecEquiv p q d σ)
    rw [Equiv.symm_apply_apply] at hS hT
    rw [hS, hT, if_pos hσ] at hk
    by_contra hn
    rw [if_neg hn] at hk
    simp at hk

/-- **The disjointness clause.**  `Disjoint S T` iff no element has both bits set — which the
machine tests as a product and a zero test. -/
theorem disjoint_iff_count (p q d : ℕ) (S T : Finset (Fin d → Fin p ⊕ Fin q)) :
    Disjoint S T ↔ (∑ t ∈ Finset.range ((p + q) ^ d),
      (if TableFill.digit 2 ((sumVecFinsetEquiv p q d S : ℕ)) t
          * TableFill.digit 2 ((sumVecFinsetEquiv p q d T : ℕ)) t = 0 then 1 else 0))
        = (p + q) ^ d := by
  classical
  rw [TableFill.count_eq_card_iff (fun _ _ => by split <;> omega), Finset.disjoint_left]
  constructor
  · intro h t ht
    have hS := sumVecFinsetEquiv_digit p q d S ⟨t, ht⟩
    have hT := sumVecFinsetEquiv_digit p q d T ⟨t, ht⟩
    simp only [Fin.val_mk] at hS hT
    rw [hS, hT]
    by_cases hm : (sumVecEquiv p q d).symm ⟨t, ht⟩ ∈ S
    · rw [if_pos hm, if_neg (h hm)]
      simp
    · rw [if_neg hm]
      simp
  · intro h σ hσ hσT
    have hk := h ((sumVecEquiv p q d σ : ℕ)) (sumVecEquiv p q d σ).isLt
    have hS := sumVecFinsetEquiv_digit p q d S (sumVecEquiv p q d σ)
    have hT := sumVecFinsetEquiv_digit p q d T (sumVecEquiv p q d σ)
    rw [Equiv.symm_apply_apply] at hS hT
    rw [hS, hT, if_pos hσ, if_pos hσT] at hk
    simp at hk

end Numbering

end Hardness.FourToOne
