import PCP.BGHSV05.Arithmetization

/-!
# A Boolean circuit for the coloring/nodal-membership predicate

This file supports the arithmetization of generalized de Bruijn graph colorings in Section 6.2 of
Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*.

`ProperWitness.exists_at` (in `PCP.BGHSV05.CSP.Universality`) builds, for a fixed de Bruijn vertex
`v`, the field-CSP local constraint that tests

```
allowed v a := ∃ c0 c1 c2 : P.Color,
  a 0 = codeFor v c0 ∧
  a 1 = codeFor (deBruijnSucc v false) c1 ∧
  a 2 = codeFor (deBruijnSucc v true) c2 ∧
  P.colorConstraint (P.vType t v) c0 c1 c2 = false ∧
  (if extraInputVertex v then P.extract c0 = none else True)
```

i.e. "the three field elements queried at `v` and its two out-neighbors decode to colors
`c0, c1, c2` obeying the type-`v` coloring constraint (and, on the guarded extra-input tail, `c0`
extracts to `⊥`)". Since `v` is *fixed* once this predicate is built (there is one such predicate
per vertex, assembled into a single polynomial by `UniColorConstraint.bundledConstraint`'s
nodal-selector sum), the vertex-dependent data `P.vType t v`, `extraInputVertex v`,
`deBruijnSucc v false/true` are *constants* of the predicate, not bits it reads. What the predicate
reads are the `h`-bit basis representations of the three field arguments `a 0, a 1, a 2` (`h` the
carrier dimension), and for each of the three blocks it tests membership in the (constant-size,
`= Fintype.card P.Color`) image of a fixed encoding `Color ↪ (Fin h → Bool)`, jointly with a lookup
into the fixed truth table `P.colorConstraint (P.vType t v) : Color → Color → Color → Bool` and the
fixed guard bit.

Expanding the resulting polynomial monomial-by-monomial (`PolynomialCircuit.polynomialCircuit`)
gives a circuit whose size is the polynomial's monomial count, which is unbounded in the carrier
dimension `h` (`P.C.poly.totalDegree` is not `O(poly h)` in general). Instead,
`exists_algCircuit_of_boolCircuit` (in `PCP.BGHSV05.CSP.Universality`), given a
`BoolCircuit (3 * h)` of size `s` and depth `d`, produces an `AlgCircuit 𝔽 3` of size
`≤ 4 * s + 3 * h * (9 * h + 2)` computing the same predicate on `H^3`. This file builds that
`BoolCircuit`, generically (no dependence on `GeneralizedDeBruijnGraphColoring`, `AdjoinRoot`, or
any other Section-6-specific type: only `Color : Type` with a `Fintype` instance, three encoding
maps `Color → (Fin h → Bool)`, and two lookup tables `ok, guard`), together with:

* `eval_coloringAllowedCircuit`: the circuit computes exactly the `allowed`-shaped predicate above
  (as an unconditional `↔`);
* `size_coloringAllowedCircuit`: size `≤ (Fintype.card Color)^3 * (9 * h + 11) + 1`, which is
  `O(h)` for the fixed `Color` of a fixed coloring problem `P`.

Feeding this into `exists_algCircuit_of_boolCircuit`'s bound gives an `AlgCircuit` of size
`≤ 4 * ((Fintype.card Color)^3 * (9 * h + 11) + 1) + 3 * h * (9 * h + 2)`, i.e. `O(h^2)` for fixed
`Color`.

The file also builds the Boolean circuits for the input-index condition and the `extract` lookup
of `fullFieldInputCondition` (the last three sections).

## Building blocks

* `orGate`: OR from `not`/`and` (De Morgan). `iffGate`: bitwise XNOR.
* `andFold`/`orFold`: `Fin n`-indexed AND/OR folds (de Bruijn-recursive, matching the style of
  `BoolCircuit.ofFun`), with exact size formulas.
* `bitTest`/`eqConstOn`: a wire block matches a *fixed* (compile-time-known) bit pattern, the
  "membership of an h-bit value in a fixed finite set" primitive specialized to one element; size
  `≤ 3 * h + 1` on an `h`-wire block regardless of the ambient wire count.
* `blockEqOn`: bitwise equality of two *variable* `h`-bit blocks (the general two-block-equality
  primitive), included for reusability even though `coloringAllowedCircuit` below only needs the
  fixed-pattern case (one side of every comparison in `allowed` is a compile-time-known code word).
* `memberOf`: membership of an `h`-bit block in the image of an arbitrary `Fintype`-indexed family
  of fixed patterns, a fold of `eqConstOn` over the index type, size `O(Fintype.card α · h)`.
* `coloringAllowedCircuit`: the assembled predicate itself.
-/

namespace PCP.BGHSV05
section
namespace ColoringPredicateBoolCircuit

noncomputable section

/-! ## OR and XNOR from the `{const, not, and}` gate set -/

/-- Logical OR, built from `not`/`and` via De Morgan (`¬(¬a ∧ ¬b)`). -/
def orGate {n : ℕ} (a b : BoolCircuit n) : BoolCircuit n :=
  BoolCircuit.not (BoolCircuit.and (BoolCircuit.not a) (BoolCircuit.not b))

@[simp] theorem eval_orGate {n : ℕ} (a b : BoolCircuit n) (x : Fin n → Bool) :
    (orGate a b).eval x = (a.eval x || b.eval x) := by
  cases h1 : a.eval x <;> cases h2 : b.eval x <;> simp [orGate, BoolCircuit.eval, h1, h2]

theorem size_orGate {n : ℕ} (a b : BoolCircuit n) :
    (orGate a b).size = a.size + b.size + 4 := by
  simp only [orGate, BoolCircuit.size]
  ring

/-- Logical biconditional (XNOR), built as `(a ∧ b) ∨ (¬a ∧ ¬b)`. -/
def iffGate {n : ℕ} (a b : BoolCircuit n) : BoolCircuit n :=
  orGate (BoolCircuit.and a b) (BoolCircuit.and (BoolCircuit.not a) (BoolCircuit.not b))

@[simp] theorem eval_iffGate {n : ℕ} (a b : BoolCircuit n) (x : Fin n → Bool) :
    (iffGate a b).eval x = (a.eval x == b.eval x) := by
  cases h1 : a.eval x <;> cases h2 : b.eval x <;> simp [iffGate, BoolCircuit.eval, h1, h2]

theorem size_iffGate {n : ℕ} (a b : BoolCircuit n) :
    (iffGate a b).size = 2 * a.size + 2 * b.size + 8 := by
  simp only [iffGate, size_orGate, BoolCircuit.size]
  ring

/-! ## `Fin`-indexed AND/OR folds -/

/-- The AND of `f 0, …, f (h-1)`, folded in de Bruijn-recursive form (matching `BoolCircuit.ofFun`'s
recursion on the top variable). -/
def andFold {n : ℕ} : (h : ℕ) → (Fin h → BoolCircuit n) → BoolCircuit n
  | 0, _ => BoolCircuit.const true
  | h + 1, f => BoolCircuit.and (f (Fin.last h)) (andFold h (fun i => f i.castSucc))

/-- The OR of `f 0, …, f (h-1)`. -/
def orFold {n : ℕ} : (h : ℕ) → (Fin h → BoolCircuit n) → BoolCircuit n
  | 0, _ => BoolCircuit.const false
  | h + 1, f => orGate (f (Fin.last h)) (orFold h (fun i => f i.castSucc))

theorem eval_andFold {n : ℕ} :
    ∀ (h : ℕ) (f : Fin h → BoolCircuit n) (x : Fin n → Bool),
      (andFold h f).eval x = true ↔ ∀ i, (f i).eval x = true
  | 0, f, x => by simp [andFold, BoolCircuit.eval]
  | h + 1, f, x => by
      simp only [andFold, BoolCircuit.eval, Bool.and_eq_true]
      rw [eval_andFold h (fun i => f i.castSucc) x]
      constructor
      · rintro ⟨h1, h2⟩ i
        exact Fin.lastCases h1 h2 i
      · intro hall
        exact ⟨hall _, fun i => hall _⟩

theorem eval_orFold {n : ℕ} :
    ∀ (h : ℕ) (f : Fin h → BoolCircuit n) (x : Fin n → Bool),
      (orFold h f).eval x = true ↔ ∃ i, (f i).eval x = true
  | 0, f, x => by simp [orFold, BoolCircuit.eval]
  | h + 1, f, x => by
      simp only [orFold, eval_orGate, Bool.or_eq_true]
      rw [eval_orFold h (fun i => f i.castSucc) x]
      constructor
      · rintro (h1 | ⟨i, hi⟩)
        · exact ⟨Fin.last h, h1⟩
        · exact ⟨i.castSucc, hi⟩
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun h1 => Or.inl h1) (fun j hj => Or.inr ⟨j, hj⟩) i hi

theorem size_andFold {n : ℕ} :
    ∀ (h : ℕ) (f : Fin h → BoolCircuit n),
      (andFold h f).size = (∑ i, (f i).size) + h + 1
  | 0, f => by simp [andFold, BoolCircuit.size]
  | h + 1, f => by
      simp only [andFold, BoolCircuit.size, size_andFold h]
      rw [Fin.sum_univ_castSucc]
      ring

theorem size_orFold {n : ℕ} :
    ∀ (h : ℕ) (f : Fin h → BoolCircuit n),
      (orFold h f).size = (∑ i, (f i).size) + 4 * h + 1
  | 0, f => by simp [orFold, BoolCircuit.size]
  | h + 1, f => by
      simp only [orFold, size_orGate, size_orFold h]
      rw [Fin.sum_univ_castSucc]
      ring

/-- A uniform size bound on an `orFold`, stated with the fold length `h` left as a free variable
(never appearing inside a dependent `Fin`-indexed sum in the conclusion), so that a numeric identity
for `h` (e.g. `Fintype.card (α × α × α) = (Fintype.card α)^3`) can be substituted afterwards by
plain `omega`/`rw` instead of rewriting under a binder. -/
theorem size_orFold_le_of_forall {n h : ℕ} (f : Fin h → BoolCircuit n) (B : ℕ)
    (hf : ∀ i, (f i).size ≤ B) : (orFold h f).size ≤ h * B + 4 * h + 1 := by
  rw [size_orFold]
  have hsum : (∑ i, (f i).size) ≤ h * B := by
    calc (∑ i, (f i).size) ≤ ∑ _i : Fin h, B := Finset.sum_le_sum (fun i _ => hf i)
      _ = h * B := by simp
  omega

/-! ## A wire matching a fixed bit / a fixed pattern -/

/-- Test whether wire `i` carries the fixed bit `b`. -/
def bitTest {n : ℕ} (i : Fin n) (b : Bool) : BoolCircuit n :=
  if b then BoolCircuit.var i else BoolCircuit.not (BoolCircuit.var i)

@[simp] theorem eval_bitTest {n : ℕ} (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    (bitTest i b).eval x = true ↔ x i = b := by
  cases b <;> simp [bitTest, BoolCircuit.eval]

theorem size_bitTest {n : ℕ} (i : Fin n) (b : Bool) : (bitTest i b).size ≤ 2 := by
  cases b <;> simp [bitTest, BoolCircuit.size]

/-- Test whether the `h`-wire block picked out by `vars` carries the fixed pattern `y`: the
"membership in a fixed finite set" primitive, specialized to one element. This is the primitive
`coloringAllowedCircuit` below uses, since every comparison in `allowed` is against a
compile-time-known code word `codeFor v c`. -/
def eqConstOn {n h : ℕ} (vars : Fin h → Fin n) (y : Fin h → Bool) : BoolCircuit n :=
  andFold h (fun i => bitTest (vars i) (y i))

theorem eval_eqConstOn {n h : ℕ} (vars : Fin h → Fin n) (y : Fin h → Bool) (x : Fin n → Bool) :
    (eqConstOn vars y).eval x = true ↔ ∀ i, x (vars i) = y i := by
  unfold eqConstOn
  rw [eval_andFold]
  simp only [eval_bitTest]

theorem size_eqConstOn {n h : ℕ} (vars : Fin h → Fin n) (y : Fin h → Bool) :
    (eqConstOn vars y).size ≤ 3 * h + 1 := by
  unfold eqConstOn
  rw [size_andFold]
  have hb : (∑ i : Fin h, (bitTest (vars i) (y i)).size) ≤ ∑ _i : Fin h, 2 :=
    Finset.sum_le_sum (fun i _ => size_bitTest (vars i) (y i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
  omega

/-- Bitwise equality of two *variable* `h`-bit blocks (general two-block equality). Not used by
`coloringAllowedCircuit` (whose comparisons are all against fixed patterns), but included as the
reusable general-purpose primitive. -/
def blockEqOn {n h : ℕ} (varsL varsR : Fin h → Fin n) : BoolCircuit n :=
  andFold h (fun i => iffGate (BoolCircuit.var (varsL i)) (BoolCircuit.var (varsR i)))

theorem eval_blockEqOn {n h : ℕ} (varsL varsR : Fin h → Fin n) (x : Fin n → Bool) :
    (blockEqOn varsL varsR).eval x = true ↔ ∀ i, x (varsL i) = x (varsR i) := by
  unfold blockEqOn
  rw [eval_andFold]
  simp only [eval_iffGate, BoolCircuit.eval, beq_iff_eq]

theorem size_blockEqOn {n h : ℕ} (varsL varsR : Fin h → Fin n) :
    (blockEqOn varsL varsR).size ≤ 12 * h + h + 1 := by
  unfold blockEqOn
  rw [size_andFold]
  have hb : (∑ i : Fin h,
      (iffGate (BoolCircuit.var (varsL i)) (BoolCircuit.var (varsR i))).size) ≤
      ∑ _i : Fin h, 12 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [size_iffGate]
    simp [BoolCircuit.size]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
  omega

/-! ## Membership of a block in a fixed, `Fintype`-indexed family of patterns -/

/-- Test whether the `h`-wire block picked out by `vars` equals `code a` for some `a : α`, `α` an
arbitrary finite index type of fixed patterns. Size `O(Fintype.card α · h)`. -/
def memberOf {n h : ℕ} {α : Type*} [Fintype α] (vars : Fin h → Fin n) (code : α → Fin h → Bool) :
    BoolCircuit n :=
  orFold (Fintype.card α) (fun k => eqConstOn vars (code ((Fintype.equivFin α).symm k)))

theorem eval_memberOf {n h : ℕ} {α : Type*} [Fintype α] (vars : Fin h → Fin n)
    (code : α → Fin h → Bool) (x : Fin n → Bool) :
    (memberOf vars code).eval x = true ↔ ∃ a : α, ∀ i, x (vars i) = code a i := by
  unfold memberOf
  rw [eval_orFold]
  simp only [eval_eqConstOn]
  exact (Equiv.exists_congr_left (p := fun a => ∀ i, x (vars i) = code a i)
    (Fintype.equivFin α)).symm

theorem size_memberOf {n h : ℕ} {α : Type*} [Fintype α] (vars : Fin h → Fin n)
    (code : α → Fin h → Bool) :
    (memberOf vars code).size ≤ Fintype.card α * (3 * h + 1) + 4 * Fintype.card α + 1 := by
  unfold memberOf
  exact size_orFold_le_of_forall _ _ (fun k => size_eqConstOn vars _)

/-! ## The assembled coloring/nodal-membership predicate -/

/-- The wires of the first `h`-bit block, `0, …, h-1`, among `3 * h` wires. -/
def blockVar0 (h : ℕ) : Fin h → Fin (3 * h) := fun i => ⟨i.val, by omega⟩
/-- The wires of the second `h`-bit block, `h, …, 2h-1`, among `3 * h` wires. -/
def blockVar1 (h : ℕ) : Fin h → Fin (3 * h) := fun i => ⟨h + i.val, by omega⟩
/-- The wires of the third `h`-bit block, `2h, …, 3h-1`, among `3 * h` wires. -/
def blockVar2 (h : ℕ) : Fin h → Fin (3 * h) := fun i => ⟨2 * h + i.val, by omega⟩

/-- The single-triple disjunct: block `0` reads code word `code0 c0`, block `1` reads
`code1 c1`, block `2` reads `code2 c2`, the lookup table `ok` allows the triple, and the guard
table `guard` allows `c0`. This is `allowed v` for `(c0, c1, c2) = ccc`, with `ok`/`guard`
standing for `fun c0 c1 c2 => !(P.colorConstraint (P.vType t v) c0 c1 c2)` and
`fun c0 => decide (¬ extraInputVertex v) || decide (P.extract c0 = none)` respectively. -/
def tripleCircuit {h : ℕ} {Color : Type*}
    (code0 code1 code2 : Color → Fin h → Bool) (ok : Color → Color → Color → Bool)
    (guard : Color → Bool) (ccc : Color × Color × Color) : BoolCircuit (3 * h) :=
  BoolCircuit.and
    (BoolCircuit.and (eqConstOn (blockVar0 h) (code0 ccc.1))
      (eqConstOn (blockVar1 h) (code1 ccc.2.1)))
    (BoolCircuit.and (eqConstOn (blockVar2 h) (code2 ccc.2.2))
      (BoolCircuit.const (ok ccc.1 ccc.2.1 ccc.2.2 && guard ccc.1)))

theorem eval_tripleCircuit {h : ℕ} {Color : Type*}
    (code0 code1 code2 : Color → Fin h → Bool) (ok : Color → Color → Color → Bool)
    (guard : Color → Bool) (ccc : Color × Color × Color) (x : Fin (3 * h) → Bool) :
    (tripleCircuit code0 code1 code2 ok guard ccc).eval x = true ↔
      (∀ i, x (blockVar0 h i) = code0 ccc.1 i) ∧
        (∀ i, x (blockVar1 h i) = code1 ccc.2.1 i) ∧
        (∀ i, x (blockVar2 h i) = code2 ccc.2.2 i) ∧
        ok ccc.1 ccc.2.1 ccc.2.2 = true ∧ guard ccc.1 = true := by
  simp only [tripleCircuit, BoolCircuit.eval, Bool.and_eq_true, eval_eqConstOn]
  tauto

/-- **The assembled coloring/nodal-membership predicate** of Section 6.2: given a fixed finite
`Color` type, fixed encoding maps `code0, code1, code2 : Color → (Fin h → Bool)` for the three
queried blocks, a fixed lookup table `ok : Color → Color → Color → Bool` and a fixed guard table
`guard : Color → Bool`, a `BoolCircuit (3 * h)` deciding
`∃ c0 c1 c2, (block 0 = code0 c0) ∧ (block 1 = code1 c1) ∧ (block 2 = code2 c2) ∧ ok c0 c1 c2 ∧
guard c0`, i.e. exactly `allowed v` from
`ProperWitness.exists_at` once `code0 := codeFor v`, `code1 := codeFor (deBruijnSucc v false)`,
`code2 := codeFor (deBruijnSucc v true)`,
`ok := fun c0 c1 c2 => !(P.colorConstraint (P.vType t v) c0 c1 c2)`, and
`guard := fun c0 => decide (¬ extraInputVertex v) || decide (P.extract c0 = none)`. -/
def coloringAllowedCircuit {h : ℕ} {Color : Type*} [Fintype Color]
    (code0 code1 code2 : Color → Fin h → Bool) (ok : Color → Color → Color → Bool)
    (guard : Color → Bool) : BoolCircuit (3 * h) :=
  orFold (Fintype.card (Color × Color × Color))
    (fun k =>
      tripleCircuit code0 code1 code2 ok guard ((Fintype.equivFin (Color × Color × Color)).symm k))

/-- `coloringAllowedCircuit` accepts exactly the wire assignments whose three blocks are code words
`code0 c0`, `code1 c1`, `code2 c2` of a triple allowed by `ok` with `guard c0` true. -/
theorem eval_coloringAllowedCircuit {h : ℕ} {Color : Type*} [Fintype Color]
    (code0 code1 code2 : Color → Fin h → Bool) (ok : Color → Color → Color → Bool)
    (guard : Color → Bool) (x : Fin (3 * h) → Bool) :
    (coloringAllowedCircuit code0 code1 code2 ok guard).eval x = true ↔
      ∃ c0 c1 c2 : Color,
        (∀ i, x (blockVar0 h i) = code0 c0 i) ∧
          (∀ i, x (blockVar1 h i) = code1 c1 i) ∧
          (∀ i, x (blockVar2 h i) = code2 c2 i) ∧
          ok c0 c1 c2 = true ∧ guard c0 = true := by
  unfold coloringAllowedCircuit
  rw [eval_orFold,
    (Fintype.equivFin (Color × Color × Color)).exists_congr_left
      (p := fun ccc => (tripleCircuit code0 code1 code2 ok guard ccc).eval x = true) |>.symm]
  simp only [eval_tripleCircuit, Prod.exists]

/-- **Size bound**: `O(h)` for fixed `Color`. There are `(Fintype.card Color)^3` disjuncts, each of
size `≤ 9 * h + 7` (three `≤ 3h+1`-size membership tests plus a constant, folded by two `and`s),
folded by `orFold`'s `+4` per disjunct plus a `+1` base. -/
theorem size_coloringAllowedCircuit {h : ℕ} {Color : Type*} [Fintype Color]
    (code0 code1 code2 : Color → Fin h → Bool) (ok : Color → Color → Color → Bool)
    (guard : Color → Bool) :
    (coloringAllowedCircuit code0 code1 code2 ok guard).size ≤
      (Fintype.card Color) ^ 3 * (9 * h + 11) + 1 := by
  have htriple : ∀ ccc : Color × Color × Color,
      (tripleCircuit code0 code1 code2 ok guard ccc).size ≤ 9 * h + 7 := by
    intro ccc
    have h0 := size_eqConstOn (blockVar0 h) (code0 ccc.1)
    have h1 := size_eqConstOn (blockVar1 h) (code1 ccc.2.1)
    have h2 := size_eqConstOn (blockVar2 h) (code2 ccc.2.2)
    simp only [tripleCircuit, BoolCircuit.size]
    omega
  -- Stated with the definition left folded, so the two occurrences of `Fintype.card
  -- (Color × Color × Color)` below are plain `ℕ` multipliers, not a dependent `Fin`-index; this
  -- is what makes the later `rw [hcard]` well-typed.
  have hb : (coloringAllowedCircuit code0 code1 code2 ok guard).size ≤
      Fintype.card (Color × Color × Color) * (9 * h + 7) +
        4 * Fintype.card (Color × Color × Color) + 1 := by
    unfold coloringAllowedCircuit
    exact size_orFold_le_of_forall _ _ (fun k => htriple _)
  have hcard : Fintype.card (Color × Color × Color) = (Fintype.card Color) ^ 3 := by
    simp [Fintype.card_prod, pow_succ, pow_zero, mul_comm]
  rw [hcard] at hb
  have hexpand : (Fintype.card Color) ^ 3 * (9 * h + 11) =
      (Fintype.card Color) ^ 3 * (9 * h + 7) + 4 * (Fintype.card Color) ^ 3 := by ring
  omega

/-! ## A less-than-a-constant comparator, and the "designated coordinates" membership primitive

`fullFieldInputCondition`'s two existentials (in `PCP.BGHSV05.FieldCSP.Assembly`) ask whether a
field element `x` equals `P.I i` for some `i` below a bound (`K`, or `2 ^ t`). In the concrete
construction (`exists_uniAlgCSP_of_coloring`/`_proper`, in `PCP.BGHSV05.CSP.Universality`), `P.I` is
`uniInputEquiv`: an *affine* map reading the point's own coordinate bits at `t` designated ambient
positions (`uniSlin`'s basis `uniSbasis` is spanned by ambient power-basis vectors at positions
`frameTailPosition t j`), not an arbitrary lookup table. So `∃ i, P.I i = x` is decidable from `x`'s
own basis-coordinate bits by (a) checking every *non*-designated coordinate matches a fixed pattern
(coset membership) and (b) comparing the designated coordinates, read off in a fixed bit order,
against the constant bound. Both are `O(t)`-size Boolean conditions, unlike a `Θ(K)` lookup over
arbitrary data. This section builds a `< K` comparator on `t` designated wires (`ltConstBits`/
`ltConstCircuit`) and the combined "coset + prefix" membership test (`designatedPrefixCircuit`). The
direct bit read of `designatedPrefixCircuit` does not match `uniInputEquiv`'s bit order
(`uniInputEquiv_hI_false`); the shifted variant in the next section is built for it. The shifted
test is related to the concrete `uniInputEquiv`/`uniSbasis` by `uniInputEquiv_satisfies_hI` in
`PCP.BGHSV05.FieldCircuit.CSPDecision`. The circuits here are generic, as `coloringAllowedCircuit`
above is generic in `Color`. -/

/-- The natural number represented by `t` Booleans, bit `i` (`Fin.zero` first) contributing
`2 ^ i.val`, matching `natBits`'s `Nat.testBit` convention (in `PCP.BGHSV05.CSP.Universality`). -/
def boolsToNat : (t : ℕ) → (Fin t → Bool) → ℕ
  | 0, _ => 0
  | t + 1, β => boolsToNat t (fun i => β i.castSucc) + (if β (Fin.last t) then 2 ^ t else 0)

theorem boolsToNat_lt_two_pow : ∀ (t : ℕ) (β : Fin t → Bool), boolsToNat t β < 2 ^ t
  | 0, β => by simp [boolsToNat]
  | t + 1, β => by
      have IH := boolsToNat_lt_two_pow t (fun i => β i.castSucc)
      simp only [boolsToNat, pow_succ]
      split_ifs <;> omega

/-- **Digit reconstruction**: the bits of `K` (below `2 ^ t`), read as an LSB-first `boolsToNat`,
reconstruct `K` itself. -/
theorem boolsToNat_testBit_eq_of_lt :
    ∀ (t : ℕ) (K : ℕ), K < 2 ^ t → boolsToNat t (fun i : Fin t => K.testBit i.val) = K
  | 0, K, hK => by simp only [pow_zero] at hK; interval_cases K; simp [boolsToNat]
  | t + 1, K, hK => by
      have hmod : K % 2 ^ t < 2 ^ t := Nat.mod_lt _ (by positivity)
      have hlow : ∀ i : Fin t, K.testBit i.val = (K % 2 ^ t).testBit i.val := by
        intro i
        rw [Nat.testBit_mod_two_pow]
        simp [i.isLt]
      have IH := boolsToNat_testBit_eq_of_lt t (K % 2 ^ t) hmod
      have hrw : (fun i : Fin t => K.testBit i.castSucc.val)
          = fun i : Fin t => (K % 2 ^ t).testBit i.val := by
        funext i; exact hlow i
      show boolsToNat t (fun i : Fin t => K.testBit i.castSucc.val) +
          (if K.testBit (Fin.last t).val then 2 ^ t else 0) = K
      rw [hrw, IH, Fin.val_last]
      by_cases h2 : 2 ^ t ≤ K
      · have ht : K.testBit t = true :=
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h2 (by rw [pow_succ] at hK; omega)
        have hq : K / 2 ^ t = 1 := by
          have h1 : K / 2 ^ t < 2 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            rw [pow_succ] at hK; omega
          have h0 : 1 ≤ K / 2 ^ t := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
          omega
        have hdm : 2 ^ t * (K / 2 ^ t) + K % 2 ^ t = K := Nat.div_add_mod K (2 ^ t)
        rw [hq] at hdm
        simp only [ht, ite_true]
        omega
      · have hf : K.testBit t = false := Nat.testBit_lt_two_pow (by omega)
        have hmodK : K % 2 ^ t = K := Nat.mod_eq_of_lt (by omega)
        rw [hf]
        simp only [Bool.false_eq_true, ite_false]
        omega

/-- Compares the `t`-bit number read (LSB-first) from wires `bits` against the fixed bit pattern
`kbit`, peeling off the most-significant remaining bit at each step. -/
def ltConstBits {n : ℕ} : (t : ℕ) → (bits : Fin t → Fin n) → (kbit : Fin t → Bool) → BoolCircuit n
  | 0, _, _ => BoolCircuit.const false
  | t + 1, bits, kbit =>
      if kbit (Fin.last t) then
        orGate (BoolCircuit.not (BoolCircuit.var (bits (Fin.last t))))
          (BoolCircuit.and (BoolCircuit.var (bits (Fin.last t)))
            (ltConstBits t (fun i => bits i.castSucc) (fun i => kbit i.castSucc)))
      else
        BoolCircuit.and (BoolCircuit.not (BoolCircuit.var (bits (Fin.last t))))
          (ltConstBits t (fun i => bits i.castSucc) (fun i => kbit i.castSucc))

theorem eval_ltConstBits {n : ℕ} :
    ∀ (t : ℕ) (bits : Fin t → Fin n) (kbit : Fin t → Bool) (x : Fin n → Bool),
      (ltConstBits t bits kbit).eval x = true ↔
        boolsToNat t (fun i => x (bits i)) < boolsToNat t kbit
  | 0, bits, kbit, x => by simp [ltConstBits, BoolCircuit.eval, boolsToNat]
  | t + 1, bits, kbit, x => by
      have IH := eval_ltConstBits t (fun i => bits i.castSucc) (fun i => kbit i.castSucc) x
      have hB := boolsToNat_lt_two_pow t (fun i => x (bits i.castSucc))
      have hK := boolsToNat_lt_two_pow t (fun i => kbit i.castSucc)
      simp only [boolsToNat]
      unfold ltConstBits
      by_cases hxb : x (bits (Fin.last t)) = true
      · by_cases hkb : kbit (Fin.last t) = true
        · simp [hxb, hkb, eval_orGate, BoolCircuit.eval, IH]
        · have hkb' : kbit (Fin.last t) = false := by simpa using hkb
          simp [hxb, hkb', BoolCircuit.eval]
          omega
      · have hxb' : x (bits (Fin.last t)) = false := by simpa using hxb
        by_cases hkb : kbit (Fin.last t) = true
        · simp [hxb', hkb, eval_orGate, BoolCircuit.eval]
          omega
        · have hkb' : kbit (Fin.last t) = false := by simpa using hkb
          simp [hxb', hkb', BoolCircuit.eval, IH]

/-- `ltConstBits`, wrapped so that `K ≥ 2 ^ t` (every `t`-bit number qualifies) is handled without
representing `K` itself in `t` bits (which would silently truncate `K` to `K % 2 ^ t`). -/
def ltConstCircuit {n : ℕ} (t : ℕ) (bits : Fin t → Fin n) (K : ℕ) : BoolCircuit n :=
  if 2 ^ t ≤ K then BoolCircuit.const true else ltConstBits t bits (fun i => K.testBit i.val)

theorem eval_ltConstCircuit {n : ℕ} (t : ℕ) (bits : Fin t → Fin n) (K : ℕ) (x : Fin n → Bool) :
    (ltConstCircuit t bits K).eval x = true ↔ boolsToNat t (fun i => x (bits i)) < K := by
  unfold ltConstCircuit
  split_ifs with h2
  · simp only [BoolCircuit.eval]
    exact iff_of_true trivial (lt_of_lt_of_le (boolsToNat_lt_two_pow t _) h2)
  · rw [eval_ltConstBits, boolsToNat_testBit_eq_of_lt t K (by omega)]

theorem size_ltConstBits {n : ℕ} :
    ∀ (t : ℕ) (bits : Fin t → Fin n) (kbit : Fin t → Bool),
      (ltConstBits t bits kbit).size ≤ 8 * t + 1
  | 0, bits, kbit => by simp [ltConstBits, BoolCircuit.size]
  | t + 1, bits, kbit => by
      have IH := size_ltConstBits t (fun i => bits i.castSucc) (fun i => kbit i.castSucc)
      unfold ltConstBits
      split_ifs <;>
        simp only [size_orGate, BoolCircuit.size] <;> omega

theorem size_ltConstCircuit {n : ℕ} (t : ℕ) (bits : Fin t → Fin n) (K : ℕ) :
    (ltConstCircuit t bits K).size ≤ 8 * t + 1 := by
  unfold ltConstCircuit
  split_ifs
  · simp [BoolCircuit.size]
  · exact size_ltConstBits t bits _

/-! ## Coset + prefix membership -/

/-- Every wire outside `pos`'s image must carry the fixed bit `offsetBits` names for it. -/
def nonDesignatedMatch {h t : ℕ} (pos : Fin t → Fin h) (offsetBits : Fin h → Bool) :
    BoolCircuit h :=
  andFold h (fun j => if _ : ∃ i, pos i = j then BoolCircuit.const true
    else bitTest j (offsetBits j))

theorem eval_nonDesignatedMatch {h t : ℕ} (pos : Fin t → Fin h) (offsetBits : Fin h → Bool)
    (x : Fin h → Bool) :
    (nonDesignatedMatch pos offsetBits).eval x = true ↔
      ∀ j : Fin h, j ∉ Set.range pos → x j = offsetBits j := by
  unfold nonDesignatedMatch
  rw [eval_andFold]
  constructor
  · intro hall j hj
    have hj' : ¬ ∃ i, pos i = j := by
      simpa [Set.mem_range] using hj
    have := hall j
    rwa [dite_eq_right hj', eval_bitTest] at this
  · intro hall j
    by_cases hj : ∃ i, pos i = j
    · rw [dite_eq_left hj]; rfl
    · rw [dite_eq_right hj]
      exact (eval_bitTest j (offsetBits j) x).2 (hall j (by simpa [Set.mem_range] using hj))

theorem size_nonDesignatedMatch {h t : ℕ} (pos : Fin t → Fin h) (offsetBits : Fin h → Bool) :
    (nonDesignatedMatch pos offsetBits).size ≤ 4 * h + 1 := by
  unfold nonDesignatedMatch
  have hb : ∀ j : Fin h,
      (if _ : ∃ i, pos i = j then BoolCircuit.const true else bitTest j (offsetBits j)).size ≤
        3 := by
    intro j
    split_ifs
    · simp [BoolCircuit.size]
    · exact (size_bitTest j (offsetBits j)).trans (by norm_num)
  calc (andFold h (fun j => if _ : ∃ i, pos i = j then BoolCircuit.const true
      else bitTest j (offsetBits j))).size
      = (∑ j : Fin h, (if _ : ∃ i, pos i = j then BoolCircuit.const true
          else bitTest j (offsetBits j)).size) + h + 1 := size_andFold h _
    _ ≤ (∑ _j : Fin h, 3) + h + 1 := by
        gcongr with j
        exact hb j
    _ = 4 * h + 1 := by simp; ring

/-- **The input-index membership test, abstracted**: given `t` designated coordinate
positions `pos` and the fixed pattern `offsetBits` every other coordinate must match, decide
whether a wire assignment matches `offsetBits` off `pos`'s image *and* the designated bits, read
off via `pos`, encode (LSB-first) a number below `K`. -/
def designatedPrefixCircuit {h : ℕ} (t : ℕ) (pos : Fin t → Fin h) (offsetBits : Fin h → Bool)
    (K : ℕ) : BoolCircuit h :=
  BoolCircuit.and (nonDesignatedMatch pos offsetBits) (ltConstCircuit t pos K)

theorem eval_designatedPrefixCircuit {h : ℕ} (t : ℕ) (pos : Fin t → Fin h)
    (offsetBits : Fin h → Bool) (K : ℕ) (x : Fin h → Bool) :
    (designatedPrefixCircuit t pos offsetBits K).eval x = true ↔
      (∀ j : Fin h, j ∉ Set.range pos → x j = offsetBits j) ∧
        boolsToNat t (fun i => x (pos i)) < K := by
  unfold designatedPrefixCircuit
  simp only [BoolCircuit.eval, Bool.and_eq_true, eval_nonDesignatedMatch, eval_ltConstCircuit]

theorem size_designatedPrefixCircuit {h : ℕ} (t : ℕ) (pos : Fin t → Fin h)
    (offsetBits : Fin h → Bool) (K : ℕ) :
    (designatedPrefixCircuit t pos offsetBits K).size ≤ 4 * h + 8 * t + 3 := by
  unfold designatedPrefixCircuit
  have h1 := size_nonDesignatedMatch pos offsetBits
  have h2 := size_ltConstCircuit t pos K
  simp only [BoolCircuit.size]
  omega

/-! ## The shifted, order-corrected designated-prefix test

`designatedPrefixCircuit`'s raw `boolsToNat t (fun i => x (pos i)) < K` reads the designated wires
in the same order `boolsToNat` itself uses (`Fin.zero` first, LSB-first). The concrete input map
(`uniInputEquiv`, used in `PCP.BGHSV05.FieldCircuit.CSPDecision`) does not write its index in that
order: its designated coordinate at `pos k` carries `reversedNatBits t i' k`, which is `i'`'s binary
digits both bit-reversed and shifted by `finRotate`'s cyclic `+1`. Composing `pos` with the
bit-reversal permutation `revIdx` undoes the reversal (turning the read-off into the standard
LSB-first digits of `i'.1 + 1 mod 2 ^ t`); the residual `+1`/wraparound is handled by comparing
against `K + 1` (`≤ K` instead of `< K`) together with an explicit zero/wraparound case. -/

/-- Bit-order reversal on `Fin t`: wire `k` after `revIdx` reads what wire `t - 1 - k` read before.
Composing a wire-index function with `revIdx` means "read the same wires, MSB-first". -/
def revIdx (t : ℕ) : Fin t → Fin t := fun k => ⟨t - 1 - k.val, by omega⟩

@[simp] theorem revIdx_val (t : ℕ) (k : Fin t) : (revIdx t k).val = t - 1 - k.val := rfl

@[simp] theorem revIdx_revIdx (t : ℕ) (k : Fin t) : revIdx t (revIdx t k) = k := by
  ext
  simp only [revIdx]
  omega

/-- `boolsToNat` vanishes exactly on the all-`false` pattern: the zero/wraparound test needed to
detect the boundary case where `reversedNatBits`'s `finRotate` shift wraps around to `0`. -/
theorem boolsToNat_eq_zero_iff :
    ∀ (t : ℕ) (β : Fin t → Bool), boolsToNat t β = 0 ↔ ∀ i, β i = false
  | 0, β => by simp [boolsToNat]
  | t + 1, β => by
      have IH := boolsToNat_eq_zero_iff t (fun i => β i.castSucc)
      have h2 : (0 : ℕ) < 2 ^ t := by positivity
      simp only [boolsToNat]
      by_cases hlast : β (Fin.last t) = true
      · simp only [hlast, ite_true]
        constructor
        · intro h; omega
        · intro hall; exact absurd (hall (Fin.last t)) (by simp [hlast])
      · have hlast' : β (Fin.last t) = false := by simpa using hlast
        simp only [hlast', ite_false, Bool.false_eq_true, add_zero]
        rw [IH]
        constructor
        · intro hj i
          refine Fin.lastCases hlast' ?_ i
          intro j; exact hj j
        · intro hall j
          exact hall j.castSucc

/-- **The core `≤`-vs-wraparound test**: given a value `v` read (LSB-first) from `t` wires,
decide "`v` (or its wraparound `2 ^ t`, when `v = 0`) is `≤ K`". This is the fact
`designatedPrefixCircuitShifted` needs about `(finRotate (2 ^ t) i').val`, since `finRotate`
represents `i'.1 + 1` unless it wraps to `0` (at `i'.1 = 2 ^ t - 1`, where the represented value
is understood as `2 ^ t`). -/
def designatedIndexBelowCircuit {n : ℕ} (t : ℕ) (bits : Fin t → Fin n) (K : ℕ) : BoolCircuit n :=
  orGate
    (BoolCircuit.and (BoolCircuit.not (eqConstOn bits (fun _ => false)))
      (ltConstCircuit t bits (K + 1)))
    (BoolCircuit.and (eqConstOn bits (fun _ => false)) (BoolCircuit.const (decide (2 ^ t ≤ K))))

theorem eval_designatedIndexBelowCircuit {n : ℕ} (t : ℕ) (bits : Fin t → Fin n) (K : ℕ)
    (x : Fin n → Bool) :
    (designatedIndexBelowCircuit t bits K).eval x = true ↔
      (boolsToNat t (fun i => x (bits i)) ≠ 0 ∧ boolsToNat t (fun i => x (bits i)) ≤ K) ∨
        (boolsToNat t (fun i => x (bits i)) = 0 ∧ 2 ^ t ≤ K) := by
  unfold designatedIndexBelowCircuit
  set v := boolsToNat t (fun i => x (bits i)) with hv
  have hzero : (eqConstOn bits (fun _ : Fin t => false)).eval x = true ↔ v = 0 := by
    rw [hv, eval_eqConstOn, boolsToNat_eq_zero_iff]
  have hle : (ltConstCircuit t bits (K + 1)).eval x = true ↔ v ≤ K := by
    rw [hv, eval_ltConstCircuit]; omega
  rw [eval_orGate]
  by_cases hz : v = 0
  · have hz' : (eqConstOn bits fun _ : Fin t => false).eval x = true := hzero.mpr hz
    simp [BoolCircuit.eval, hz', hz]
  · have hz' : ¬ (eqConstOn bits fun _ : Fin t => false).eval x = true := fun h => hz (hzero.mp h)
    have hz'' : (eqConstOn bits fun _ : Fin t => false).eval x = false := by
      revert hz'; cases (eqConstOn bits fun _ : Fin t => false).eval x <;> simp
    simp [BoolCircuit.eval, hz'', hz, hle]

theorem size_designatedIndexBelowCircuit {n : ℕ} (t : ℕ) (bits : Fin t → Fin n) (K : ℕ) :
    (designatedIndexBelowCircuit t bits K).size ≤ 14 * t + 11 := by
  unfold designatedIndexBelowCircuit
  have h1 := size_eqConstOn bits (fun _ : Fin t => false)
  have h2 := size_ltConstCircuit t bits (K + 1)
  simp only [size_orGate, BoolCircuit.size]
  omega

/-- **The membership test matching `uniInputEquiv`**: `nonDesignatedMatch`'s coset condition,
combined with the `pos`-designated bits, read in `revIdx` (MSB-first) order, encoding a value `≤ K`
(with the `= 0` case standing in for the wraparound value `2 ^ t`). This is what `hI` needs at the
concrete `uniInputEquiv`, where `designatedPrefixCircuit`'s direct `< K` read is wrong. -/
def designatedPrefixCircuitShifted {h : ℕ} (t : ℕ) (pos : Fin t → Fin h) (offsetBits : Fin h → Bool)
    (K : ℕ) : BoolCircuit h :=
  BoolCircuit.and (nonDesignatedMatch pos offsetBits)
    (designatedIndexBelowCircuit t (fun k => pos (revIdx t k)) K)

theorem eval_designatedPrefixCircuitShifted {h : ℕ} (t : ℕ) (pos : Fin t → Fin h)
    (offsetBits : Fin h → Bool) (K : ℕ) (x : Fin h → Bool) :
    (designatedPrefixCircuitShifted t pos offsetBits K).eval x = true ↔
      (∀ j : Fin h, j ∉ Set.range pos → x j = offsetBits j) ∧
        ((boolsToNat t (fun k => x (pos (revIdx t k))) ≠ 0 ∧
            boolsToNat t (fun k => x (pos (revIdx t k))) ≤ K) ∨
          (boolsToNat t (fun k => x (pos (revIdx t k))) = 0 ∧ 2 ^ t ≤ K)) := by
  unfold designatedPrefixCircuitShifted
  simp only [BoolCircuit.eval, Bool.and_eq_true, eval_nonDesignatedMatch,
    eval_designatedIndexBelowCircuit]

theorem size_designatedPrefixCircuitShifted {h : ℕ} (t : ℕ) (pos : Fin t → Fin h)
    (offsetBits : Fin h → Bool) (K : ℕ) :
    (designatedPrefixCircuitShifted t pos offsetBits K).size ≤ 4 * h + 14 * t + 13 := by
  unfold designatedPrefixCircuitShifted
  have h1 := size_nonDesignatedMatch pos offsetBits
  have h2 := size_designatedIndexBelowCircuit t (fun k => pos (revIdx t k)) K
  simp only [BoolCircuit.size]
  omega

/-! ## The single-argument "extract" lookup in `fullFieldInputCondition`

`P.extract : P.𝔽 → Option Bool` is, in the concrete construction, `extractFromBits ∘ bitsOf` (in
`PCP.BGHSV05.CSP.Universality`): decode the payload against a fixed, `Fintype Color`-indexed family
of codewords, read a fixed tag bit, and look `extractC` up on the decoded `Color`. This is cheap
because `Fintype.card Color` is fixed once the coloring problem is fixed (see `l47Coloring` in
`PCP.BGHSV05.Coloring.DeBruijnEmbedding`), the same "enumerate over `Color`" device
`coloringAllowedCircuit` uses. -/

/-- Wire `h` of an `(h+1)`-wire block. -/
def extraBit (h : ℕ) : Fin (h + 1) := Fin.natAdd h (0 : Fin 1)

/-- Wires `0, …, h-1` of an `(h+1)`-wire block. -/
def blockOf (h : ℕ) : Fin h → Fin (h + 1) := Fin.castAdd 1

/-- `extractFromBits`'s "`= some (wire h)`" branch: some `c` matches the block, the tag bit is
off, and `extractC c` names the value the last wire carries. `Fintype.card Color`-many disjuncts,
each cheap. -/
def extractSomeCircuit {h : ℕ} {Color : Type*} [Fintype Color] (code : Color → Fin h → Bool)
    (tag : Fin h) (extractC : Color → Option Bool) : BoolCircuit (h + 1) :=
  orFold (Fintype.card Color) (fun k =>
    match extractC ((Fintype.equivFin Color).symm k) with
    | none => BoolCircuit.const false
    | some b =>
        BoolCircuit.and
          (BoolCircuit.and (eqConstOn (blockOf h) (code ((Fintype.equivFin Color).symm k)))
            (bitTest (blockOf h tag) false))
          (bitTest (extraBit h) b))

theorem eval_extractSomeCircuit {h : ℕ} {Color : Type*} [Fintype Color]
    (code : Color → Fin h → Bool) (tag : Fin h) (extractC : Color → Option Bool)
    (x : Fin (h + 1) → Bool) :
    (extractSomeCircuit code tag extractC).eval x = true ↔
      ∃ c : Color, (∀ i, x (blockOf h i) = code c i) ∧ x (blockOf h tag) = false ∧
        extractC c = some (x (extraBit h)) := by
  unfold extractSomeCircuit
  constructor
  · intro heval
    rw [eval_orFold] at heval
    obtain ⟨k, hk⟩ := heval
    refine ⟨(Fintype.equivFin Color).symm k, ?_⟩
    rcases hc : extractC ((Fintype.equivFin Color).symm k) with _ | b
    · rw [hc] at hk; simp [BoolCircuit.eval] at hk
    · rw [hc] at hk
      simp only [BoolCircuit.eval, Bool.and_eq_true, eval_eqConstOn, eval_bitTest] at hk
      exact ⟨hk.1.1, hk.1.2, by rw [hk.2]⟩
  · rintro ⟨c, hcode, htag, hextract⟩
    rw [eval_orFold]
    refine ⟨(Fintype.equivFin Color) c, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [hextract]
    simp only [BoolCircuit.eval, Bool.and_eq_true, eval_eqConstOn, eval_bitTest]
    exact ⟨⟨hcode, htag⟩, trivial⟩

theorem size_extractSomeCircuit {h : ℕ} {Color : Type*} [Fintype Color]
    (code : Color → Fin h → Bool) (tag : Fin h) (extractC : Color → Option Bool) :
    (extractSomeCircuit code tag extractC).size ≤
      Fintype.card Color * (3 * h + 8) + 4 * Fintype.card Color + 1 := by
  unfold extractSomeCircuit
  have hb : ∀ k : Fin (Fintype.card Color),
      (match extractC ((Fintype.equivFin Color).symm k) with
        | none => BoolCircuit.const false
        | some b =>
            BoolCircuit.and
              (BoolCircuit.and (eqConstOn (blockOf h) (code ((Fintype.equivFin Color).symm k)))
                (bitTest (blockOf h tag) false))
              (bitTest (extraBit h) b)).size ≤ 3 * h + 8 := by
    intro k
    rcases extractC ((Fintype.equivFin Color).symm k) with _ | b
    · simp [BoolCircuit.size]
    · have h1 := size_eqConstOn (blockOf h) (code ((Fintype.equivFin Color).symm k))
      have h2 := size_bitTest (blockOf h tag) false
      have h3 := size_bitTest (extraBit h) b
      simp only [BoolCircuit.size]
      omega
  exact size_orFold_le_of_forall _ _ hb

/-- `extractFromBits`'s "`= none`" branch: either no `c` matches the block at all, or one does but
the tag bit is on. -/
def extractNoneCircuit {h : ℕ} {Color : Type*} [Fintype Color] (code : Color → Fin h → Bool)
    (tag : Fin h) : BoolCircuit h :=
  orGate (BoolCircuit.not (memberOf (fun i => i) code))
    (BoolCircuit.and (memberOf (fun i => i) code) (bitTest tag true))

theorem eval_extractNoneCircuit {h : ℕ} {Color : Type*} [Fintype Color]
    (code : Color → Fin h → Bool) (tag : Fin h) (x : Fin h → Bool) :
    (extractNoneCircuit code tag).eval x = true ↔
      (¬ ∃ c : Color, ∀ i, x i = code c i) ∨
        ((∃ c : Color, ∀ i, x i = code c i) ∧ x tag = true) := by
  unfold extractNoneCircuit
  rcases hm : (memberOf (fun i => i) code).eval x with _ | _
  · have hmiff := eval_memberOf (fun i : Fin h => i) code x
    rw [hm] at hmiff
    simp only [Bool.false_eq_true, false_iff] at hmiff
    simp [eval_orGate, BoolCircuit.eval, hm, hmiff]
  · have hmiff := eval_memberOf (fun i : Fin h => i) code x
    rw [hm] at hmiff
    simp only [true_iff] at hmiff
    simp [eval_orGate, BoolCircuit.eval, hm, hmiff, eval_bitTest]

theorem size_extractNoneCircuit {h : ℕ} {Color : Type*} [Fintype Color]
    (code : Color → Fin h → Bool) (tag : Fin h) :
    (extractNoneCircuit code tag).size ≤ 2 * (Fintype.card Color * (3 * h + 1) +
      4 * Fintype.card Color + 1) + 8 := by
  unfold extractNoneCircuit
  have hm := size_memberOf (fun i : Fin h => i) code
  have hb := size_bitTest tag true
  simp only [size_orGate, BoolCircuit.size]
  omega

end

end ColoringPredicateBoolCircuit
end
end PCP.BGHSV05
