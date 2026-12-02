import PCP.DFKRS.Foundations
import PCP.Sumcheck.Basic
import PCP.Sumcheck.Soundness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DFKRS Section 5: restricted equation systems and the product-check

Section 5 ("Sum-Check Algorithm") of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP
characterizations of NP: towards a polynomially-small error-probability", uses the telescoping
identity `∑_{Fin (n+1) → H} f = ∑_{Fin n → H} ∑_{a : H} f (snoc · a)` (proved generically in
`PCP.Sumcheck.Basic`) to perform a sequence of *system-representation* transforms on equation
systems:

* `Lemma 5.6 (Product-check)` — converts an arbitrary `n`-variable system to a
  *restricted* equation system (Definition 5.1) with constant *core* dependency
  by introducing a single auxiliary domain `F` with the parameters
  `r(F) = |F|^{1/4}`, `s(F) = |F|^{1/8}`, `d(F) = Θ(log^{1−β} n)`.
* `Lemma 5.7 (Arithmetization)` — reduces active-dependency once the active
  variables are confined to a *principal cube*.
* `Lemma 5.8 (Curve-extension)` — folds a degree-`r` LDF-reader on a domain of
  dimension `d` into a reader on a *curve* domain of dimension `1` with the
  appropriate degree blow-up.
* `Proposition 5.4 (Gap-preserving)` — system-representation algorithms
  preserve completeness and lose at most `O(|F|^{-1/2})` in the soundness gap.

This file defines restricted equation systems (Definition 5.1) and restates the telescoping
identities of `PCP.Sumcheck.Basic` in the `PCP.DFKRS` namespace. It constructs the Lemma 5.6
product-check system `prodCheckSystem` and proves its completeness and soundness, including the
`(λ₀, λ₁)`-averaging identity for its satisfied fraction and the `Ω(|F|^{-5/8})` bound on the
fraction of input equations satisfied by the recovered assignment. Lemmas 5.7 and 5.8 appear
here only through the structures `ArithmetizationOutput` and `CurveExtensionOutput`, which list
properties of their outputs; this file does not construct those outputs.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*}

/-! ### Re-exports of the sumcheck core

The telescoping identities of `PCP.Sumcheck.Basic`, restated in the `PCP.DFKRS` namespace. -/

/-- DFKRS Section 5 sumcheck identity (one-step telescoping form).
Restates `PCP.sum_eq_sum_snoc_of_step` from `PCP.Sumcheck.Basic`. -/
theorem sum_eq_sum_snoc_of_step [Fintype F]
    {K : Type*} [AddCommMonoid K] (n : ℕ)
    (F_partial : (Fin n → F) → K) (G : (Fin (n + 1) → F) → K)
    (hstep : ∀ x : Fin n → F, F_partial x = ∑ a : F, G (Fin.snoc x a)) :
    (∑ x : Fin n → F, F_partial x) = ∑ y : Fin (n + 1) → F, G y :=
  PCP.sum_eq_sum_snoc_of_step n F_partial G hstep

/-- DFKRS Section 5 sumcheck telescoping over `m` steps. Restates
`PCP.sumcheck_telescopes`. -/
theorem sumcheck_telescopes [Fintype F]
    {K : Type*} [AddCommMonoid K]
    (P : (n : ℕ) → (Fin n → F) → K)
    (m : ℕ)
    (hstep : ∀ ⦃n : ℕ⦄, n < m → ∀ x : Fin n → F,
      P n x = ∑ a : F, P (n + 1) (Fin.snoc x a))
    (hzero : P 0 Fin.elim0 = 0) :
    (∑ x : Fin m → F, P m x) = 0 :=
  PCP.sumcheck_telescopes P m hstep hzero

/-! ### Definition 5.1 — Restricted equation systems

A *restricted* equation system has its variables partitioned into a finite
collection of *active domains* `(Dom_active)` (carrying low-degree assignments)
and *core variables* `(Var_core)` (read freely). Each equation has
*active-dependency* `D*` (number of active-domain mentions) and *core-dependency*
`D_c` (number of core-variable mentions).

We model this with a structure capturing the data; the algorithmic content of
Lemma 5.6 etc. produces values of this structure from an arbitrary input
quadratic system. -/

/-- The data of a restricted equation system: a finite collection of active
domains, a core-variable type, and a finite collection of equations. Each
equation is a function from the active LDFs (one per active domain) and a
core assignment to `F`, treated as the "equation value"; an assignment is
*satisfying* if the value is zero. -/
structure RestrictedEqSystem (F : Type*) [CommSemiring F] [DecidableEq F] where
  /-- Indexing type for active domains (in universe `0`). -/
  ActIdx : Type
  /-- Each active domain. -/
  activeDomain : ActIdx → Domain F
  /-- Indexing type for core variables. -/
  CoreIdx : Type
  /-- Indexing type for equations. -/
  EqIdx : Type
  /-- Each equation: a function evaluating to `F` given LDFs for the active
  domains and an assignment for the core variables. -/
  evalEq : EqIdx → (∀ i : ActIdx, LDF F (activeDomain i).dim (activeDomain i).upperDeg) →
    (CoreIdx → F) → F
  /-- Per-equation active-dependency: number of active-domain entries
  actually consulted by `evalEq`. -/
  activeDep : EqIdx → ℕ
  /-- Per-equation core-dependency: number of core-variable entries actually
  consulted by `evalEq`. -/
  coreDep : EqIdx → ℕ

namespace RestrictedEqSystem

variable [CommSemiring F] [DecidableEq F]

/-- An assignment to a restricted system: pick an LDF for each active domain
and a value for each core variable. -/
structure Assignment (Sys : RestrictedEqSystem F) where
  active : ∀ i : Sys.ActIdx, LDF F (Sys.activeDomain i).dim (Sys.activeDomain i).upperDeg
  core : Sys.CoreIdx → F

/-- The equation evaluates to zero under the assignment iff the assignment
satisfies the equation. -/
def Assignment.satisfies (Sys : RestrictedEqSystem F) (a : Sys.Assignment) (e : Sys.EqIdx) : Prop :=
  Sys.evalEq e a.active a.core = 0

/-- The *gap* of a restricted system at an assignment: the fraction of
equations the assignment satisfies (taking `0` for an empty equation set). -/
def Assignment.satFrac {Sys : RestrictedEqSystem F} [Fintype Sys.EqIdx]
    (a : Sys.Assignment) : ℝ := by
  classical
  exact if h : Fintype.card Sys.EqIdx = 0 then 0
    else (((Finset.univ : Finset Sys.EqIdx).filter
      (fun e => Sys.evalEq e a.active a.core = 0)).card : ℝ) /
      (Fintype.card Sys.EqIdx : ℝ)

/-! ### Basic range bounds for `satFrac` -/

/-- `satFrac` is always nonnegative. -/
theorem Assignment.satFrac_nonneg {Sys : RestrictedEqSystem F} [Fintype Sys.EqIdx]
    (a : Sys.Assignment) : 0 ≤ a.satFrac := by
  classical
  unfold Assignment.satFrac
  split_ifs with h
  · exact le_refl 0
  · positivity

/-- `satFrac` is always at most `1`. -/
theorem Assignment.satFrac_le_one {Sys : RestrictedEqSystem F} [Fintype Sys.EqIdx]
    (a : Sys.Assignment) : a.satFrac ≤ 1 := by
  classical
  unfold Assignment.satFrac
  split_ifs with h
  · norm_num
  · have h_card_pos : 0 < (Fintype.card Sys.EqIdx : ℝ) := by
      have : 0 < Fintype.card Sys.EqIdx := Nat.pos_of_ne_zero h
      exact_mod_cast this
    rw [div_le_one h_card_pos]
    have h_filter_le :
        ((Finset.univ : Finset Sys.EqIdx).filter
          (fun e => Sys.evalEq e a.active a.core = 0)).card ≤
        (Finset.univ : Finset Sys.EqIdx).card :=
      Finset.card_filter_le _ _
    have : ((Finset.univ : Finset Sys.EqIdx).card : ℝ) = (Fintype.card Sys.EqIdx : ℝ) := by
      rw [Finset.card_univ]
    rw [← this]
    exact_mod_cast h_filter_le

end RestrictedEqSystem

/-! ### Lemma 5.6 (Product-check): output properties

The product-check transformation takes an arbitrary quadratic equation system
(with up to `n` variables per equation) and outputs a restricted equation
system with a single active domain `F` and constant *core* dependency. The
new system's parameters are:

* a single active domain with `r(F) = |F|^{1/4}`, `s(F) = |F|^{1/8}`,
  `d(F) = Θ(log^{1−β} n)`,
* per-equation `coreDep ≤ C` for an absolute constant `C`,
* `activeDep = 1`.

The structure `ProductCheckOutput` records these output properties; the construction is
`prodCheckOutput` below. -/

/-! ### Product-check degree-window relations (Lemma 5.6)

The product-check fixes the degree window `s(F) = |F|^{1/8}`, `r(F) = |F|^{1/4}`. These
satisfy the clean rpow relations `s(F)² = r(F)` and `r(F)² = |F|^{1/2}` (the threshold
appearing in the arithmetization/curve-extension/linearization conditions of
Lemmas 5.7–5.9), and `s(F) ≤ r(F)` (consistent with `lower ≤ upper`). -/

/-- `s(F)² = r(F)`: `(q^{1/8})² = q^{1/4}`. -/
theorem prodCheck_s_sq_eq_r (q : ℝ) (hq : 0 ≤ q) :
    (q ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = q ^ ((1 : ℝ) / 4) := by
  rw [← Real.rpow_natCast (q ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hq]
  norm_num

/-- `r(F)² = |F|^{1/2}`: `(q^{1/4})² = q^{1/2}` — the threshold of Lemmas 5.7–5.9. -/
theorem prodCheck_r_sq_eq_sqrt (q : ℝ) (hq : 0 ≤ q) :
    (q ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = q ^ ((1 : ℝ) / 2) := by
  rw [← Real.rpow_natCast (q ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hq]
  norm_num

/-- `s(F) ≤ r(F)`: `q^{1/8} ≤ q^{1/4}` for `q ≥ 1`. -/
theorem prodCheck_s_le_r (q : ℝ) (hq : 1 ≤ q) :
    q ^ ((1 : ℝ) / 8) ≤ q ^ ((1 : ℝ) / 4) :=
  Real.rpow_le_rpow_of_exponent_le hq (by norm_num)

/-- The paper's large-field condition `2 < q^(1/8)` gives the integer degree window
`⌈q^(1/8)⌉ ≤ ⌊q^(1/4)⌋`, which is the hypothesis `lowerDeg ≤ upperDeg` of
`prodCheckDomain`. -/
theorem prodCheck_degreeWindow_of_eighth_gt_two (q : ℝ) (hq : 0 < q)
    (h8 : 2 < q ^ ((1 : ℝ) / 8)) :
    ⌈q ^ ((1 : ℝ) / 8)⌉₊ ≤ ⌊q ^ ((1 : ℝ) / 4)⌋₊ := by
  let x := q ^ ((1 : ℝ) / 8)
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg hq.le _
  have hx_two : 2 < x := h8
  have hx_one : 1 ≤ x := by linarith
  have hx_sq : x + 1 ≤ x ^ (2 : ℕ) := by
    nlinarith [sq_nonneg (x - 1)]
  have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := by
    exact (Nat.ceil_lt_add_one hx_nonneg).le
  have hpow : x ^ (2 : ℕ) = q ^ ((1 : ℝ) / 4) := by
    dsimp [x]
    exact prodCheck_s_sq_eq_r q hq.le
  apply Nat.le_floor
  calc
    (⌈x⌉₊ : ℝ) ≤ x + 1 := hceil
    _ ≤ x ^ (2 : ℕ) := hx_sq
    _ = q ^ ((1 : ℝ) / 4) := hpow

/-- Field-cardinality specialization of `prodCheck_degreeWindow_of_eighth_gt_two`. -/
theorem prodCheck_degreeWindow_of_card_eighth_gt_two
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊ := by
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact prodCheck_degreeWindow_of_eighth_gt_two (Fintype.card F : ℝ) hq hcard

/-- The paper's large-field condition `2 < q^(1/8)` implies `1 < q`. -/
theorem prodCheck_card_gt_one_of_eighth_gt_two (q : ℝ) (hq : 0 ≤ q)
    (h8 : 2 < q ^ ((1 : ℝ) / 8)) :
    1 < q := by
  by_contra hnot
  have hq_le : q ≤ 1 := le_of_not_gt hnot
  have hpow_le : q ^ ((1 : ℝ) / 8) ≤ 1 :=
    Real.rpow_le_one hq hq_le (by norm_num)
  linarith

/-- Field-cardinality specialization of `prodCheck_card_gt_one_of_eighth_gt_two`. -/
theorem prodCheck_fieldCard_gt_one_of_card_eighth_gt_two
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    1 < (Fintype.card F : ℝ) := by
  have hq : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  exact prodCheck_card_gt_one_of_eighth_gt_two (Fintype.card F : ℝ) hq hcard

/-- If an input LDF degree is at most `q^(1/8)`, then the doubled-product
degree `k + k` fits under `floor(q^(1/4))` in the paper large-field regime.
This is the integer form used by product-check completeness. -/
theorem prodCheck_double_degree_le_floor_quarter_of_degree_le_eighth
    (q : ℝ) (hq : 0 < q) (h8 : 2 < q ^ ((1 : ℝ) / 8)) {k : ℕ}
    (hk : (k : ℝ) ≤ q ^ ((1 : ℝ) / 8)) :
    k * 1 + k * 1 ≤ ⌊q ^ ((1 : ℝ) / 4)⌋₊ := by
  let x := q ^ ((1 : ℝ) / 8)
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg hq.le _
  have hx_two : 2 < x := h8
  have htwo_x_le_sq : 2 * x ≤ x ^ (2 : ℕ) := by
    nlinarith [mul_nonneg hx_nonneg (by norm_num : (0 : ℝ) ≤ 2), hx_two]
  have hk2 : (2 : ℝ) * (k : ℝ) ≤ 2 * x :=
    mul_le_mul_of_nonneg_left hk (by norm_num)
  have hpow : x ^ (2 : ℕ) = q ^ ((1 : ℝ) / 4) := by
    dsimp [x]
    exact prodCheck_s_sq_eq_r q hq.le
  apply Nat.le_floor
  calc
    ((k * 1 + k * 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      simp only [mul_one, Nat.cast_add]
      ring
    _ ≤ 2 * x := hk2
    _ ≤ x ^ (2 : ℕ) := htwo_x_le_sq
    _ = q ^ ((1 : ℝ) / 4) := hpow

/-! ### Product-check soundness core (Lemma 5.6 / Proposition 5.11, Eq. (5.12))

The core of the product-check *soundness* argument is the
following Schwartz–Zippel consequence (DFKRS Eq. (5.12) and the paragraph
after it): the two sides of the product-test, `g(x₁,x₂)` and `f(x₁)·f(x₂)`,
are LDFs of degree at most `2·r(F)`. *Different* LDFs of such parameters agree
on at most an `O(2r(F)/|F|) = O(|F|^{-3/4})` fraction of points; since the
feasible assignment satisfies them on an `Ω(|F|^{-5/8})` fraction — which is
*larger* than `O(|F|^{-3/4})` — the two LDFs must be equal everywhere.
Hence the assignment to the new domain `F` represents an assignment
to the original system `Ψ`.

The lemmas below instantiate the `PCP.Polynomial.SchwartzZippel`/`LDF.disagree_fraction`
machinery for the product-test LDF shape, producing the *consistency* conclusion of
Proposition 5.11 from the agreement hypothesis. -/

/-- The product of an `[r₁,d]`-LDF and an `[r₂,d]`-LDF is an `[r₁+r₂,d]`-LDF.
This is the algebraic shape of the two sides of the product-test in Eq. (5.12):
`g` is an `[r(F),·]`-LDF and `f(x₁)·f(x₂)` is a product of two `[r(F),·]`-LDFs,
hence an `[2·r(F),·]`-LDF. -/
def LDF.mul {F : Type*} [CommSemiring F] {d r₁ r₂ : ℕ}
    (p : LDF F d r₁) (q : LDF F d r₂) : LDF F d (r₁ + r₂) where
  poly := p.poly * q.poly
  total_degree_le :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add p.total_degree_le q.total_degree_le)

@[simp] theorem LDF.mul_eval {F : Type*} [CommSemiring F] {d r₁ r₂ : ℕ}
    (p : LDF F d r₁) (q : LDF F d r₂) (x : Fin d → F) :
    (p.mul q).eval x = p.eval x * q.eval x := by
  unfold LDF.mul LDF.eval
  simp

/-- **Schwartz–Zippel agreement-forces-equality** (the contrapositive of
`LDF.disagree_fraction`). If two degree-`r` LDFs agree on a *strictly larger*
than `r/|F|` fraction of points, then their underlying polynomials are equal.

This is the logical step taken in DFKRS Eq. (5.12): "the LDFs … agree on
an `Ω(|F|^{-5/8})` fraction and are hence equal", because the disagreement
fraction of distinct LDFs is bounded by `r/|F|`. -/
theorem LDF.poly_eq_of_eventProb_agree_gt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d r : ℕ} {p q : LDF F d r}
    (h : (r : ℝ) / (Fintype.card F : ℝ) <
      Probability.eventProb (fun x : Fin d → F => p.eval x = q.eval x)) :
    p.poly = q.poly := by
  by_contra hne
  exact absurd (LDF.disagree_fraction hne) (not_le.mpr h)

/-- LDFs whose underlying polynomials are equal evaluate identically everywhere. -/
theorem LDF.eval_eq_of_poly_eq {F : Type*} [CommSemiring F] {d r : ℕ}
    {p q : LDF F d r} (h : p.poly = q.poly) (x : Fin d → F) :
    p.eval x = q.eval x := by
  unfold LDF.eval; rw [h]

/-- **Product-check consistency** (the core of DFKRS Proposition 5.11 /
Eq. (5.12)). Suppose the feasible assignment to the new domain is a degree-`R`
LDF `g`, and the "product representation" `f₁₂` (modelling `f(x₁)·f(x₂)`) is
also a degree-`R` LDF. If the product-test `g = f₁₂` holds on *more than*
`R/|F|` fraction of the random test points — in particular if it holds on the
paper's `Ω(|F|^{-5/8})` fraction, which exceeds `R/|F| = O(|F|^{-3/4})` for
`R = 2r(F) = O(|F|^{1/4})` — then `g` and `f₁₂` agree at every point.

Concretely: the assignment `g` to `F` is forced to be the honest product
encoding `f₁₂`, so it represents an assignment `A` to `Ψ`. This is the
statement that drives the restriction/soundness direction of Lemma 5.6. -/
theorem prodCheck_consistency {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d R : ℕ} (g f₁₂ : LDF F d R)
    (hagree : (R : ℝ) / (Fintype.card F : ℝ) <
      Probability.eventProb (fun x : Fin d → F => g.eval x = f₁₂.eval x)) :
    ∀ x : Fin d → F, g.eval x = f₁₂.eval x :=
  fun x => LDF.eval_eq_of_poly_eq (LDF.poly_eq_of_eventProb_agree_gt hagree) x

/-- **Product-check gap inequality** (Eq. (5.12) quantitative comparison). For a
field size `q = |F|` with `q^{1/8} > 2` (true for `q ≥ 2⁹`, well within the
paper's regime `|F| = 2^{log^β n}`), the product-test degree bound `2·q^{1/4}`
divided by `q` is *strictly less* than the paper's satisfaction threshold
`q^{-5/8}`. This is exactly the `O(|F|^{-3/4}) < Ω(|F|^{-5/8})` comparison that
makes the two product-test LDFs equal in Eq. (5.12). -/
theorem prodCheck_gap_lt (q : ℝ) (hq : 0 < q) (h8 : 2 < q ^ ((1 : ℝ) / 8)) :
    2 * q ^ ((1 : ℝ) / 4) / q < q ^ (-(5 : ℝ) / 8) := by
  rw [div_lt_iff₀ hq]
  have hne : q ≠ 0 := ne_of_gt hq
  have key : q ^ (-(5 : ℝ) / 8) * q = q ^ ((1 : ℝ) / 4) * q ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_add_one hne, ← Real.rpow_add hq]
    norm_num
  rw [key]
  have hpos : 0 < q ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hq _
  nlinarith [h8, hpos]

/-- Product-check consistency in the paper's quantitative regime: if the two product-test
LDFs have degree `R ≤ 2·|F|^{1/4}` (so `R/|F| ≤ 2·|F|^{-3/4}`), the comparison
`2·|F|^{-3/4} < |F|^{-5/8}` holds, and the product test passes on at least a `|F|^{-5/8}`
fraction of points, then the two LDFs agree everywhere. The comparison is a hypothesis here;
`prodCheck_gap_lt` proves it from `|F|^{1/8} > 2`, and `prodCheck_soundness` combines the two. -/
theorem prodCheck_consistency_of_paper_threshold
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d R : ℕ} (g f₁₂ : LDF F d R)
    (hR : (R : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4))
    (hgap : 2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8))
    (hsat : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
      Probability.eventProb (fun x : Fin d → F => g.eval x = f₁₂.eval x)) :
    ∀ x : Fin d → F, g.eval x = f₁₂.eval x := by
  apply prodCheck_consistency g f₁₂
  have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hRdiv : (R : ℝ) / (Fintype.card F : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4) / (Fintype.card F : ℝ) := by
    gcongr
  linarith [hRdiv, hgap, hsat]

/-- **Product-check soundness, Eq. (5.12) form.** If the product-test sides `g, f₁₂` are
degree-`R` LDFs with `R ≤ 2·|F|^{1/4}`, the field satisfies `|F|^{1/8} > 2`, and the product test
passes on at least a `|F|^{-5/8}` fraction of points, then `g` agrees with `f₁₂` everywhere. The
proof combines `prodCheck_gap_lt` with `prodCheck_consistency_of_paper_threshold`. This is the
soundness conclusion of DFKRS Proposition 5.11. -/
theorem prodCheck_soundness {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d R : ℕ} (g f₁₂ : LDF F d R)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hR : (R : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4))
    (hsat : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
      Probability.eventProb (fun x : Fin d → F => g.eval x = f₁₂.eval x)) :
    ∀ x : Fin d → F, g.eval x = f₁₂.eval x := by
  have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  exact prodCheck_consistency_of_paper_threshold g f₁₂ hR
    (prodCheck_gap_lt _ hcard_pos hcard) hsat

/-- The properties of the output of the product-check (Lemma 5.6): a restricted equation
system with a single active domain `D` whose degree and dimension parameters lie in the paper's
window, constant core-dependency, and active-dependency one. -/
structure ProductCheckOutput (F : Type*) [CommSemiring F] [DecidableEq F]
    [Fintype F] (n : ℕ) (β : ℝ) where
  /-- The single active domain. -/
  D : Domain F
  /-- The restricted equation system produced. -/
  Sys : RestrictedEqSystem F
  /-- The active domain is exactly `D`. -/
  active_domain_eq : ∃ (h : Sys.ActIdx ≃ Unit),
    Sys.activeDomain (h.symm ()) = D
  /-- Lower-degree parameter window: `s(F) ≥ |F|^{1/8}` (paper notation; we
  state it as an `ℝ` inequality on the `Nat` cast). -/
  lower_deg_bound : ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) : ℝ) ≤ D.lowerDeg
  /-- Upper-degree parameter window: `r(F) ≤ |F|^{1/4}`. -/
  upper_deg_bound : (D.upperDeg : ℝ) ≤ ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 4) : ℝ)
  /-- Dimension parameter window: `d(F) = Θ(log^{1−β} n)`; only the upper bound is
  required. -/
  dim_bound : ∃ Cdim : ℝ, (D.dim : ℝ) ≤ Cdim * (Real.log n) ^ (1 - β)
  /-- Constant core-dependency: there is an absolute constant `Ccore` such
  that every equation depends on at most `Ccore` core variables. -/
  core_dep_const : ∃ Ccore : ℕ, ∀ e : Sys.EqIdx, Sys.coreDep e ≤ Ccore
  /-- Active-dependency one: every equation depends on exactly one active
  domain (the single `D`). -/
  active_dep_one : ∀ e : Sys.EqIdx, Sys.activeDep e = 1

/-! ### The product-check construction (Lemma 5.6, §5.6)

We build the product-check transformation at the `RestrictedEqSystem` level, following
DFKRS §5.6:

* The input quadratic system `Ψ` is modelled as a `RestrictedEqSystem` with no
  active domains, core variables `Fin n`, and equation set `EqIn`; each
  equation evaluates a quadratic form on the `Fin n → F` core assignment
  (`ProductCheckInput`).
* Every variable `v` of `Ψ` is associated (by an injection `xPt`) with a point
  `xPt v ∈ F^d`, and a distinguished point `xI ∈ F^d` represents the value `1`.
  Points of the active domain `F^{2d}` are pairs `(x₁, x₂)`, formed with
  `Fin.append`.
* The output system has *one* active domain `D` of dimension `2d`, lower-degree
  `⌈|F|^{1/8}⌉` and upper-degree `⌊|F|^{1/4}⌋`. For every input equation `ψ`
  and every point `(x₁, x₂) ∈ F^{2d}` and every linear-combination coefficient
  pair `(λ₀, λ₁)`, the output has one equation: the linear combination
  `λ₀ · (arithmetized ψ) + λ₁ · (product-test g(x₁,xI)·g(x₂,xI) − g(x₁,x₂))`.
  The arithmetized `ψ` reads variable `v` as `g(xPt v, xI)` and a product `u·v`
  as `g(xPt u, xPt v)`; both are values of the single active LDF `g`, so the
  active-dependency is `1`. The quadratic term, the additional out-of-cube
  variable, and the constant of each equation are placed in the *core*
  (bounded by `3`).

The soundness (restriction) direction is driven by `prodCheck_soundness`: a
feasible assignment `g` passing an `|F|^{-5/8}` fraction of the product-tests
forces `g(x₁,x₂) = f(x₁)·f(x₂)` everywhere, where `f x = g(x, xI)`. -/

/-- A pair of `F^d`-points assembled into a point of `F^{d+d}` via `Fin.append`.
This is the `F^{2d}` point `(x₁, x₂)` of DFKRS §5.6. -/
def pairPoint {F : Type*} {d : ℕ} (x₁ x₂ : Fin d → F) : Fin (d + d) → F :=
  Fin.append x₁ x₂

/-- The uniformized input quadratic system `Ψ` of DFKRS §5.6.

The index `n` is the number of global variables (the points `xPt v`); each equation reads
`queryArity` of them through `varMap`. The structure does not tie `n` to the instance size
that appears in the asymptotic hypotheses `|F| = 2^{Θ(log^β n)}` and `d = Θ(log^{1-β} n)`.

We model an equation as a quadratic form in its local slots: a constant, a linear part
(coefficient per slot), and a quadratic part (coefficient per ordered pair of slots). The
*arithmetized* form reads variable `v` as the active LDF value `g(xPt v, xI)` and the product
`u·v` as `g(xPt u, xPt v)`. -/
structure ProductCheckInput (F : Type) [CommSemiring F] [DecidableEq F]
    (n : ℕ) where
  /-- Equation index type. -/
  EqIn : Type
  /-- The number of variable slots exposed by one equation.  This is separate
  from `n`, the global variable-table size: the final Lemma 3.1 output has a
  constant local arity over a polynomial-size global table. -/
  queryArity : ℕ
  /-- Dimension parameter `d` so that the active domain has dimension `2d`. -/
  d : ℕ
  /-- Locations of the global variables in `F^d` (the points `xᵥ`). -/
  xPt : Fin n → (Fin d → F)
  /-- The distinguished point `xI ∈ F^d` representing the value `1`. -/
  xI : Fin d → F
  /-- The global variable represented by each local slot of an equation. -/
  varMap : EqIn → Fin queryArity → Fin n
  /-- Constant term of each equation. -/
  cst : EqIn → F
  /-- Linear-part coefficients, indexed by the equation's local slots. -/
  lin : EqIn → Fin queryArity → F
  /-- Quadratic-part coefficients, indexed by pairs of local slots. -/
  quad : EqIn → Fin queryArity → Fin queryArity → F

namespace ProductCheckInput

variable {F : Type} [CommSemiring F] [DecidableEq F] {n : ℕ}

/-- The raw value of equation `e` of `Ψ` under a variable assignment
`A : Fin n → F`: `cst + ∑ᵥ lin v · A v + ∑_{u,v} quad u v · A u · A v`. -/
def rawEval (Ψ : ProductCheckInput F n) (e : Ψ.EqIn) (A : Fin n → F) : F :=
  Ψ.cst e + (∑ i, Ψ.lin e i * A (Ψ.varMap e i)) +
    ∑ i, ∑ j, Ψ.quad e i j *
      (A (Ψ.varMap e i) * A (Ψ.varMap e j))

/-- The arithmetized value of equation `e`, reading variables and products
through an active LDF `g : LDF F (d+d) r`: variable `v ↦ g(xPt v, xI)` and
product `u·v ↦ g(xPt u, xPt v)`. -/
def arithEval {r : ℕ} (Ψ : ProductCheckInput F n) (e : Ψ.EqIn)
    (g : LDF F (Ψ.d + Ψ.d) r) : F :=
  Ψ.cst e + (∑ i, Ψ.lin e i *
      g.eval (pairPoint (Ψ.xPt (Ψ.varMap e i)) Ψ.xI)) +
    ∑ i, ∑ j, Ψ.quad e i j *
      g.eval (pairPoint (Ψ.xPt (Ψ.varMap e i)) (Ψ.xPt (Ψ.varMap e j)))

/-- The product-test residual at the point `(x₁, x₂)`:
`g(x₁,xI)·g(x₂,xI) − g(x₁,x₂)` (so the test passes iff this is `0`). Stated for
a `CommRing` so the subtraction is available. -/
def prodTestResidual {F : Type} [CommRing F] [DecidableEq F] {n : ℕ}
    {r : ℕ} (Ψ : ProductCheckInput F n) (g : LDF F (Ψ.d + Ψ.d) r)
    (x₁ x₂ : Fin Ψ.d → F) : F :=
  g.eval (pairPoint x₁ Ψ.xI) * g.eval (pairPoint x₂ Ψ.xI) -
    g.eval (pairPoint x₁ x₂)

end ProductCheckInput

/-! ### Lemma 5.7 (Arithmetization) and Lemma 5.8 (Curve-extension): output properties

These lemmas reduce the active-dependency and, separately, the active-domain dimension. Here
they are recorded only as properties of an output restricted equation system. -/

/-- The properties of the output of Lemma 5.7 (Arithmetization), applied to a system whose
active variables lie in a principal cube: an output restricted system whose active-dependency
is bounded by an absolute constant. -/
structure ArithmetizationOutput (F : Type*) [CommSemiring F] [DecidableEq F]
    (Sys_in : RestrictedEqSystem F) where
  /-- The output restricted system. -/
  Sys_out : RestrictedEqSystem F
  /-- The active-dependency is uniformly bounded by an absolute constant. -/
  active_dep_const : ∃ C : ℕ, ∀ e : Sys_out.EqIdx, Sys_out.activeDep e ≤ C

/-- The properties of the output of Lemma 5.8 (Curve-extension): an output restricted system
in which every active domain has dimension `1` (a curve). -/
structure CurveExtensionOutput (F : Type*) [CommSemiring F] [DecidableEq F]
    (Sys_in : RestrictedEqSystem F) where
  /-- The output system. -/
  Sys_out : RestrictedEqSystem F
  /-- Every active domain in the output has dimension `1` (a curve). -/
  active_domain_dim_one : ∀ i : Sys_out.ActIdx, (Sys_out.activeDomain i).dim = 1

/-! ### The product-check `Domain` and `RestrictedEqSystem`

The active domain `D` has dimension `2d`, lower degree `⌈|F|^{1/8}⌉` and upper degree
`⌊|F|^{1/4}⌋`, with parameter set the full cube `F^{2d}`. -/

/-- The product-check active domain `D` of DFKRS §5.6: dimension `2d`,
`lowerDeg = ⌈|F|^{1/8}⌉`, `upperDeg = ⌊|F|^{1/4}⌋`, parameter set the full cube.
The hypothesis `hwin : ⌈|F|^{1/8}⌉₊ ≤ ⌊|F|^{1/4}⌋₊` records the degree-window
admissibility (true for `|F|` in the paper's regime, since `q^{1/8} ≤ q^{1/4}`
leaves an integer gap). -/
def prodCheckDomain (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊) : Domain F where
  dim := d + d
  lowerDeg := ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊
  upperDeg := ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊
  param := Finset.univ
  lower_le_upper := hwin
  param_nonempty := by
    have : Nonempty (Fin (d + d) → F) := ⟨fun _ => 0⟩
    exact Finset.univ_nonempty

@[simp] theorem prodCheckDomain_dim (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ) (hwin) :
    (prodCheckDomain F d hwin).dim = d + d := rfl

@[simp] theorem prodCheckDomain_lowerDeg (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ) (hwin) :
    (prodCheckDomain F d hwin).lowerDeg =
      ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ := rfl

@[simp] theorem prodCheckDomain_upperDeg (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ) (hwin) :
    (prodCheckDomain F d hwin).upperDeg =
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊ := rfl

/-- The lower-degree window bound `|F|^{1/8} ≤ ⌈|F|^{1/8}⌉₊`. -/
theorem prodCheckDomain_lower_deg_bound (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ) (hwin) :
    ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) : ℝ) ≤ (prodCheckDomain F d hwin).lowerDeg := by
  rw [prodCheckDomain_lowerDeg]
  exact Nat.le_ceil _

/-- The upper-degree window bound `⌊|F|^{1/4}⌋₊ ≤ |F|^{1/4}`. -/
theorem prodCheckDomain_upper_deg_bound (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ) (hwin) :
    ((prodCheckDomain F d hwin).upperDeg : ℝ) ≤ ((Fintype.card F : ℝ) ^ ((1 : ℝ) / 4) : ℝ) := by
  rw [prodCheckDomain_upperDeg]
  refine Nat.floor_le ?_
  positivity

/-- The product-check upper-degree window satisfies the Claim-3.4 square-gap
condition for the canonical choice `ρ = |F|^{-1/4}`. This is the numerical
content behind the paper's use of `r(F) = |F|^{1/4}` in Claim 4.14:
`4·r(F)/|F| ≤ |F|^{-1/2} = (|F|^{-1/4})²`. -/
theorem prodCheckDomain_squareGap_quarter (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    4 * (((prodCheckDomain F d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
      (Fintype.card F : ℝ)) ≤
      ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 4)) ^ (2 : ℕ) := by
  let q : ℝ := Fintype.card F
  have hqpos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hupper :
      ((prodCheckDomain F d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) ≤
        q ^ ((1 : ℝ) / 4) := by
    dsimp [q]
    exact prodCheckDomain_upper_deg_bound F d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)
  have hq14_eq :
      q ^ ((1 : ℝ) / 4) = (q ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (q ^ ((1 : ℝ) / 8)) 2,
      ← Real.rpow_mul hqpos.le]
    norm_num
  have hq14_gt_four : 4 < q ^ ((1 : ℝ) / 4) := by
    rw [hq14_eq]
    have hroot_pos : 0 < q ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hqpos _
    nlinarith [hcard, hroot_pos]
  have hpow_rhs :
      (q ^ (-(1 : ℝ) / 4)) ^ (2 : ℕ) * q =
        (q ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast (q ^ (-(1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hqpos.le]
    nth_rewrite 2 [← Real.rpow_one q]
    rw [← Real.rpow_add hqpos]
    rw [← Real.rpow_natCast (q ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hqpos.le]
    norm_num
  have htarget :
      4 * (q ^ ((1 : ℝ) / 4) / q) ≤
        (q ^ (-(1 : ℝ) / 4)) ^ (2 : ℕ) := by
    have hrewrite :
        4 * (q ^ ((1 : ℝ) / 4) / q) =
          (4 * q ^ ((1 : ℝ) / 4)) / q := by
      ring
    rw [hrewrite]
    rw [div_le_iff₀ hqpos]
    rw [hpow_rhs]
    have hroot_nonneg : 0 ≤ q ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hqpos.le _
    nlinarith [hq14_gt_four, hroot_nonneg]
  calc
    4 * (((prodCheckDomain F d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) / q)
        ≤ 4 * (q ^ ((1 : ℝ) / 4) / q) := by
          gcongr
    _ ≤ (q ^ (-(1 : ℝ) / 4)) ^ (2 : ℕ) := htarget

/-- The product-check upper-degree window also satisfies the Claim 3.4 square-gap condition
for the larger choice `ρ = |F|^{-1/8}`, which leaves more room in the final Claim 3.4 margin. -/
theorem prodCheckDomain_squareGap_eighth (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    4 * (((prodCheckDomain F d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
      (Fintype.card F : ℝ)) ≤
      ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ (2 : ℕ) := by
  let q : ℝ := Fintype.card F
  have hqpos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hqone : 1 < q := by
    dsimp [q]
    exact prodCheck_fieldCard_gt_one_of_card_eighth_gt_two F hcard
  have hbase : q ^ (-(1 : ℝ) / 4) ≤ q ^ (-(1 : ℝ) / 8) := by
    exact Real.rpow_le_rpow_of_exponent_le hqone.le (by norm_num)
  have hsquares :
      (q ^ (-(1 : ℝ) / 4)) ^ (2 : ℕ) ≤
        (q ^ (-(1 : ℝ) / 8)) ^ (2 : ℕ) := by
    gcongr
  exact (prodCheckDomain_squareGap_quarter F d hcard).trans hsquares

/-- The product-check upper-degree window satisfies the field condition `r/|F| ≤ ρ²/4` of the
Subspace-vs-Point bounds of Lemma 4.2, for `ρ = |F|^{-1/8}`. -/
theorem prodCheckDomain_spBaseFieldGap_eighth (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    (((prodCheckDomain F d
      (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg : ℝ) /
      (Fintype.card F : ℝ)) ≤
      ((Fintype.card F : ℝ) ^ (-(1 : ℝ) / 8)) ^ (2 : ℕ) / 4 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  rw [mul_comm]
  exact prodCheckDomain_squareGap_eighth F d hcard

/-- Product-check domain specialization of
`prodCheck_double_degree_le_floor_quarter_of_degree_le_eighth`: a low-degree
input LDF with `k ≤ |F|^(1/8)` has product degree `k+k` within the
Section 5 active-domain upper window. -/
theorem prodCheckDomain_double_degree_le_upper_of_degree_le_eighth
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) {k : ℕ}
    (hk : (k : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    k * 1 + k * 1 ≤
      (prodCheckDomain F d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).upperDeg := by
  rw [prodCheckDomain_upperDeg]
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact prodCheck_double_degree_le_floor_quarter_of_degree_le_eighth
    (Fintype.card F : ℝ) hq hcard hk

/-- Lower-window form for the completeness case: if the doubled-product degree `k + k` is at
most `|F|^(1/8)`, it lies in the product-check lower-degree window. -/
theorem prodCheckDomain_double_degree_le_lower_of_double_degree_le_eighth
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) {k : ℕ}
    (hk : ((k * 1 + k * 1 : ℕ) : ℝ) ≤
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)) :
    k * 1 + k * 1 ≤
      (prodCheckDomain F d
        (prodCheck_degreeWindow_of_card_eighth_gt_two F hcard)).lowerDeg := by
  rw [prodCheckDomain_lowerDeg]
  have hceil :
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8) ≤
        (⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hcast : ((k * 1 + k * 1 : ℕ) : ℝ) ≤
      (⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ : ℝ) :=
    hk.trans hceil
  exact_mod_cast hcast

/-! The core variables of the output system. Per DFKRS §5.6, at most three
terms per equation are placed in the core: the quadratic term, an additional
out-of-cube variable, and the constant. We model the core variable index by
`Fin 3` (a single equation reads at most these three core slots). -/

/-- The product-check output `RestrictedEqSystem` (DFKRS §5.6). One
active domain `D` (the `prodCheckDomain`), core variables `Fin 3`, and one
equation per `(input equation, point (x₁,x₂) ∈ F^{2d}, linear-combination
coefficient pair (λ₀,λ₁))`. The equation value is the linear combination
`λ₀·(arithmetized ψ) + λ₁·(product-test residual)`, read entirely through the
single active LDF `g`. -/
def prodCheckSystem {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊) : RestrictedEqSystem F where
  ActIdx := Unit
  activeDomain := fun _ => prodCheckDomain F Ψ.d hwin
  CoreIdx := Fin 3
  EqIdx := Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F)) × (F × F)
  evalEq := fun e gActive _core =>
    -- `e = (ψ, (x₁, x₂), (λ₀, λ₁))`; the single active LDF is `gActive ()`.
    let g := gActive ()
    let ψ := e.1
    let x₁ := e.2.1.1
    let x₂ := e.2.1.2
    let lam0 := e.2.2.1
    let lam1 := e.2.2.2
    lam0 * Ψ.arithEval ψ g +
      lam1 * (g.eval (pairPoint x₁ Ψ.xI) * g.eval (pairPoint x₂ Ψ.xI)
              - g.eval (pairPoint x₁ x₂))
  activeDep := fun _ => 1
  coreDep := fun _ => 3

@[simp] theorem prodCheckSystem_ActIdx {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) (hwin) :
    (prodCheckSystem Ψ hwin).ActIdx = Unit := rfl

@[simp] theorem prodCheckSystem_activeDomain {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) (hwin) (u : Unit) :
    (prodCheckSystem Ψ hwin).activeDomain u = prodCheckDomain F Ψ.d hwin := rfl

@[simp] theorem prodCheckSystem_activeDep {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) (hwin) (e) :
    (prodCheckSystem Ψ hwin).activeDep e = 1 := rfl

@[simp] theorem prodCheckSystem_coreDep {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) (hwin) (e) :
    (prodCheckSystem Ψ hwin).coreDep e = 3 := rfl

/-- The `EqIdx` of the product-check system is a `Fintype` once the
input equation set is finite (`F` is already a `Fintype`). -/
instance prodCheckSystem.instFintypeEqIdx {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) [Fintype Ψ.EqIn] (hwin) :
    Fintype (prodCheckSystem Ψ hwin).EqIdx :=
  inferInstanceAs
    (Fintype (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F)) × (F × F)))

/-! ### The query tuple of a product-check equation

For a product-check equation `(ψ, (x₁, x₂), (λ₀, λ₁))`, the LDF-reader substituted into `ψ`
must provide the values used by the arithmetized equation and by the product test:

* `g(xᵥ, xI)` for each linear variable `v`,
* `g(xᵤ, xᵥ)` for each quadratic monomial `(u,v)`,
* `g(x₁, xI)`, `g(x₂, xI)`, and `g(x₁, x₂)` for the product-test residual.

The next definitions describe this tuple and prove that evaluating the substituted equation
on it is definitionally `prodCheckSystem.evalEq`.
-/

/-- The finite tuple of active-domain points read by one generated
product-check conjunction. -/
inductive ProductCheckQuery (n : ℕ) where
  /-- The point `g(xᵥ, xI)` used for the linear coefficient of variable `v`. -/
  | var : Fin n → ProductCheckQuery n
  /-- The point `g(xᵤ, xᵥ)` used for the quadratic coefficient `(u,v)`. -/
  | quad : Fin n → Fin n → ProductCheckQuery n
  /-- The product-test point `g(x₁, xI)`. -/
  | testLeft : ProductCheckQuery n
  /-- The product-test point `g(x₂, xI)`. -/
  | testRight : ProductCheckQuery n
  /-- The product-test point `g(x₁, x₂)`. -/
  | testPair : ProductCheckQuery n
  deriving DecidableEq, Fintype

/-- The number of queries in the product-check reader tuple for an equation with `n` local
slots. -/
def productCheckQueryArity (n : ℕ) : ℕ :=
  Fintype.card (ProductCheckQuery n)

/-- The product-check query tuple is nonempty, because it always contains the
product-test coordinates. -/
theorem productCheckQueryArity_pos (n : ℕ) : 0 < productCheckQueryArity n := by
  unfold productCheckQueryArity
  exact Fintype.card_pos_iff.mpr ⟨ProductCheckQuery.testLeft⟩

/-- The product-check query tuple is exactly the disjoint union of the `n`
linear slots, the `n^2` quadratic slots, and the three product-test slots. -/
def productCheckQueryEquiv (n : ℕ) :
    ProductCheckQuery n ≃ (Fin n ⊕ (Fin n × Fin n)) ⊕ Fin 3 where
  toFun
    | ProductCheckQuery.var v => Sum.inl (Sum.inl v)
    | ProductCheckQuery.quad u v => Sum.inl (Sum.inr (u, v))
    | ProductCheckQuery.testLeft => Sum.inr 0
    | ProductCheckQuery.testRight => Sum.inr 1
    | ProductCheckQuery.testPair => Sum.inr 2
  invFun
    | Sum.inl (Sum.inl v) => ProductCheckQuery.var v
    | Sum.inl (Sum.inr uv) => ProductCheckQuery.quad uv.1 uv.2
    | Sum.inr i =>
        if i = 0 then ProductCheckQuery.testLeft
        else if i = 1 then ProductCheckQuery.testRight
        else ProductCheckQuery.testPair
  left_inv := by
    intro q
    cases q with
    | var v => simp
    | quad u v => simp
    | testLeft => simp
    | testRight => simp
    | testPair => simp
  right_inv := by
    intro x
    rcases x with ((v | uv) | i)
    · simp
    · simp
    · fin_cases i <;> simp

/-- The product-check reader arity is `n + n^2 + 3`: one query for each
linear coefficient, one for each quadratic coefficient, and three
product-test queries. -/
theorem productCheckQueryArity_eq (n : ℕ) :
    productCheckQueryArity n = n + n * n + 3 := by
  unfold productCheckQueryArity
  rw [Fintype.card_congr (productCheckQueryEquiv n)]
  simp [Fintype.card_sum, Fintype.card_prod]

/-- Canonical finite index for the product-check query tuple. -/
noncomputable def productCheckQueryFinEquiv (n : ℕ) :
    ProductCheckQuery n ≃ Fin (productCheckQueryArity n) :=
  Fintype.equivFin (ProductCheckQuery n)

/-- Interpret a product-check query as its active-domain point for a generated
equation `e = (ψ, (x₁, x₂), (λ₀, λ₁))`. -/
def prodCheckQueryPoint {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx) :
    ProductCheckQuery Ψ.queryArity → (Fin (Ψ.d + Ψ.d) → F)
  | ProductCheckQuery.var v =>
      pairPoint (Ψ.xPt (Ψ.varMap e.1 v)) Ψ.xI
  | ProductCheckQuery.quad u v =>
      pairPoint (Ψ.xPt (Ψ.varMap e.1 u)) (Ψ.xPt (Ψ.varMap e.1 v))
  | ProductCheckQuery.testLeft => pairPoint e.2.1.1 Ψ.xI
  | ProductCheckQuery.testRight => pairPoint e.2.1.2 Ψ.xI
  | ProductCheckQuery.testPair => pairPoint e.2.1.1 e.2.1.2

/-- The same query tuple, indexed by the canonical `Fin` index used by
`ConcreteTargetReader`. -/
def prodCheckFinQueryPoint {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (i : Fin (productCheckQueryArity Ψ.queryArity)) : Fin (Ψ.d + Ψ.d) → F :=
  prodCheckQueryPoint Ψ e
    ((productCheckQueryFinEquiv Ψ.queryArity).symm i)

/-- Reading a canonical `Fin` index and translating back to the query type
gives the original product-check query point. -/
theorem prodCheckFinQueryPoint_equiv {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx) (q : ProductCheckQuery Ψ.queryArity) :
    prodCheckFinQueryPoint Ψ e ((productCheckQueryFinEquiv Ψ.queryArity) q) =
      prodCheckQueryPoint Ψ e q := by
  unfold prodCheckFinQueryPoint
  exact congrArg (prodCheckQueryPoint Ψ e)
    ((productCheckQueryFinEquiv Ψ.queryArity).symm_apply_apply q)

/-- The paper's substituted product-check equation evaluated from a tuple of
reader-returned values indexed by `ProductCheckQuery n`. -/
def prodCheckPluggedEval {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (val : ProductCheckQuery Ψ.queryArity → F) : F :=
  let ψ := e.1
  let lam0 := e.2.2.1
  let lam1 := e.2.2.2
  lam0 *
      (Ψ.cst ψ + (∑ i, Ψ.lin ψ i * val (ProductCheckQuery.var i)) +
        ∑ i, ∑ j, Ψ.quad ψ i j * val (ProductCheckQuery.quad i j)) +
    lam1 *
      (val ProductCheckQuery.testLeft * val ProductCheckQuery.testRight -
        val ProductCheckQuery.testPair)

/-- The same plugged product-check equation, with values indexed by the canonical `Fin` tuple,
the form read by `ConcreteTargetReader`. -/
def prodCheckPluggedEvalFin {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (val : Fin (productCheckQueryArity Ψ.queryArity) → F) : F :=
  prodCheckPluggedEval Ψ e
    (fun q => val ((productCheckQueryFinEquiv Ψ.queryArity) q))

/-- The plugged equation is extensional in its tuple of reader-returned values. -/
theorem prodCheckPluggedEval_congr {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    {val val' : ProductCheckQuery Ψ.queryArity → F}
    (hval : ∀ q, val q = val' q) :
    prodCheckPluggedEval Ψ e val = prodCheckPluggedEval Ψ e val' := by
  have hfun : val = val' := funext hval
  simp [hfun]

/-- Evaluating the plugged tuple by an active LDF gives exactly `prodCheckSystem.evalEq`. This
is the algebraic identity behind substituting the reader into the product-check system
(§3.2). -/
theorem prodCheckPluggedEval_queryEval_eq_evalEq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F) :
    prodCheckPluggedEval Ψ e
        (fun q => g.eval (prodCheckQueryPoint Ψ e q)) =
      (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => g) core := by
  rcases e with ⟨ψ, ⟨x₁, x₂⟩, ⟨lam0, lam1⟩⟩
  change
    prodCheckPluggedEval Ψ (ψ, (x₁, x₂), (lam0, lam1))
        (fun q => g.eval (prodCheckQueryPoint Ψ (ψ, (x₁, x₂), (lam0, lam1)) q)) =
      lam0 * Ψ.arithEval ψ g +
        lam1 * (g.eval (pairPoint x₁ Ψ.xI) * g.eval (pairPoint x₂ Ψ.xI) -
          g.eval (pairPoint x₁ x₂))
  simp [prodCheckPluggedEval, prodCheckQueryPoint, ProductCheckInput.arithEval]

/-- The canonical-`Fin` plugged equation agrees with `prodCheckSystem.evalEq`
when its values come from an active LDF at the canonical query points. -/
theorem prodCheckPluggedEvalFin_queryEval_eq_evalEq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F) :
    prodCheckPluggedEvalFin Ψ e (fun i => g.eval (prodCheckFinQueryPoint Ψ e i)) =
      (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => g) core := by
  unfold prodCheckPluggedEvalFin
  rw [prodCheckPluggedEval_congr Ψ e
    (val' := fun q => g.eval (prodCheckQueryPoint Ψ e q))
    (fun q => by
      change g.eval (prodCheckFinQueryPoint Ψ e ((productCheckQueryFinEquiv Ψ.queryArity) q)) =
        g.eval (prodCheckQueryPoint Ψ e q)
      rw [prodCheckFinQueryPoint_equiv Ψ e q])]
  exact prodCheckPluggedEval_queryEval_eq_evalEq Ψ e g core

/-- If a tuple of reader-returned values agrees pointwise with an active LDF and that LDF
satisfies the product-check equation, then the plugged equation vanishes. This is the algebra
of the completeness case of Claim 3.4. -/
theorem prodCheckPluggedEval_eq_zero_of_evalEq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F) {val : ProductCheckQuery Ψ.queryArity → F}
    (hval : ∀ q, val q = g.eval (prodCheckQueryPoint Ψ e q))
    (heq : (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => g) core = 0) :
    prodCheckPluggedEval Ψ e val = 0 := by
  rw [prodCheckPluggedEval_congr Ψ e hval,
    prodCheckPluggedEval_queryEval_eq_evalEq Ψ e g core]
  exact heq

/-- Canonical-`Fin` version of
`prodCheckPluggedEval_eq_zero_of_evalEq`. -/
theorem prodCheckPluggedEvalFin_eq_zero_of_evalEq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F) {val : Fin (productCheckQueryArity Ψ.queryArity) → F}
    (hval : ∀ i, val i = g.eval (prodCheckFinQueryPoint Ψ e i))
    (heq : (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => g) core = 0) :
    prodCheckPluggedEvalFin Ψ e val = 0 := by
  unfold prodCheckPluggedEvalFin
  exact prodCheckPluggedEval_eq_zero_of_evalEq Ψ e g core
    (fun q => by rw [hval ((productCheckQueryFinEquiv Ψ.queryArity) q),
      prodCheckFinQueryPoint_equiv Ψ e q]) heq

/-- Conversely, if the plugged equation vanishes and its values are evaluations of an active LDF
at the product-check query tuple, then the corresponding `prodCheckSystem` equation vanishes.
This is the algebra of the soundness case of Claim 3.4. -/
theorem prodCheckSystem_evalEq_eq_zero_of_pluggedEval {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F) {val : ProductCheckQuery Ψ.queryArity → F}
    (hval : ∀ q, val q = g.eval (prodCheckQueryPoint Ψ e q))
    (hplug : prodCheckPluggedEval Ψ e val = 0) :
    (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => g) core = 0 := by
  rw [← prodCheckPluggedEval_queryEval_eq_evalEq Ψ e g core]
  rwa [← prodCheckPluggedEval_congr Ψ e hval]

/-- Canonical-`Fin` version of
`prodCheckSystem_evalEq_eq_zero_of_pluggedEval`. -/
theorem prodCheckSystem_evalEq_eq_zero_of_pluggedEvalFin {F : Type} [Field F]
    [Fintype F] [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) {hwin}
    (e : (prodCheckSystem Ψ hwin).EqIdx)
    (g : LDF F (prodCheckDomain F Ψ.d hwin).dim
      (prodCheckDomain F Ψ.d hwin).upperDeg)
    (core : Fin 3 → F) {val : Fin (productCheckQueryArity Ψ.queryArity) → F}
    (hval : ∀ i, val i = g.eval (prodCheckFinQueryPoint Ψ e i))
    (hplug : prodCheckPluggedEvalFin Ψ e val = 0) :
    (prodCheckSystem Ψ hwin).evalEq e (fun _ : Unit => g) core = 0 := by
  unfold prodCheckPluggedEvalFin at hplug
  exact prodCheckSystem_evalEq_eq_zero_of_pluggedEval Ψ e g core
    (fun q => by rw [hval ((productCheckQueryFinEquiv Ψ.queryArity) q),
      prodCheckFinQueryPoint_equiv Ψ e q]) hplug

/-! ### The λ-averaging counting identity (DFKRS §5.6, the (λ₀,λ₁) marginal)

For a *fixed* `(ψ, x₁, x₂)` the equation value of `prodCheckSystem` is the linear
form `λ₀·A + λ₁·B` in the two free coefficients `(λ₀,λ₁) ∈ F²`, with
`A := arithEval ψ g` and `B := prodTestResidual g x₁ x₂`. The set of `(λ₀,λ₁)`
making this vanish is:

* all of `F²` (cardinality `|F|²`) when `A = B = 0`;
* a line through the origin (cardinality `|F|`) when `(A,B) ≠ (0,0)`.

Hence averaging `satFrac` over the uniform `(λ₀,λ₁)` factor gives the
identity `satFrac = P[(A,B)=0]·(1 − 1/|F|) + 1/|F|`, where the probability is
over the uniform `(ψ,x₁,x₂)`. This *isolates* the heavy-codeword fraction
`P[(A,B)=0]` from `satFrac` with no assumptions. The lemmas below establish the
combinatorial core of that identity. The identity alone does not reach the
`|F|^{-5/8}` regime from a `2/|F|` threshold; see
`prodCheckSystem_heavyFrac_gt_of_satFrac_gt`. -/

/-- A single linear equation `c + l·B = 0` with `B ≠ 0` has exactly one solution
`l = −c/B`. The atomic count behind the `λ`-line cardinality. -/
theorem lin1_kernel_card_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (c B : F) (hB : B ≠ 0) :
    ((Finset.univ : Finset F).filter (fun l => c + l * B = 0)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨-c / B, ?_⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; field_simp at h ⊢; linear_combination h
  · intro h; subst h; field_simp; ring

/-- **The `F²`-kernel count for the `λ`-linear form.** The number of pairs
`(λ₀,λ₁) ∈ F²` with `λ₀·A + λ₁·B = 0` is `|F|²` if `A = B = 0`, and `|F|`
otherwise. This is the combinatorial content of the `(λ₀,λ₁)`-marginal of
DFKRS §5.6: a line through the origin in `F²` for `(A,B) ≠ 0`. -/
theorem lin2_kernel_card {F : Type} [Field F] [Fintype F] [DecidableEq F] (A B : F) :
    ((Finset.univ : Finset (F × F)).filter (fun p => p.1 * A + p.2 * B = 0)).card =
      if A = 0 ∧ B = 0 then Fintype.card F * Fintype.card F else Fintype.card F := by
  classical
  -- Marginalize over the first coordinate `λ₀`.
  have hmarg :
      ((Finset.univ : Finset (F × F)).filter (fun p => p.1 * A + p.2 * B = 0)).card =
        ∑ l0 : F, ((Finset.univ : Finset F).filter
          (fun l1 => l0 * A + l1 * B = 0)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    congr 1; funext l0; rw [Finset.card_filter]
  rw [hmarg]
  by_cases hB : B = 0
  · subst hB
    by_cases hA : A = 0
    · -- A = B = 0: every `(λ₀,λ₁)` works.
      subst hA
      have key : ∀ l0 : F, ((Finset.univ : Finset F).filter
          (fun l1 => l0 * (0:F) + l1 * (0:F) = 0)).card = Fintype.card F := by
        intro l0; simp [Finset.filter_true_of_mem, Finset.card_univ]
      simp_rw [key]
      simp [Finset.sum_const, Finset.card_univ]
    · -- B = 0, A ≠ 0: the inner count is `|F|` if `λ₀ = 0`, else `0`; sum `= |F|`.
      rw [ite_eq_right (by tauto)]
      have key : ∀ l0 : F, ((Finset.univ : Finset F).filter
          (fun l1 => l0 * A + l1 * (0:F) = 0)).card =
            if l0 = 0 then Fintype.card F else 0 := by
        intro l0
        by_cases h : l0 = 0
        · subst h; simp [Finset.filter_true_of_mem, Finset.card_univ]
        · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro l1 _; simp [mul_eq_zero, h, hA]
      simp_rw [key]; simp
  · -- B ≠ 0: for each `λ₀` exactly one `λ₁`; sum `= |F|`.
    rw [ite_eq_right (by tauto)]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones (Finset.univ : Finset F)]
    apply Finset.sum_congr rfl
    intro l0 _
    exact lin1_kernel_card_one (l0 * A) B hB

/-! ### The honest product encoding `g(x₁,x₂) = f(x₁)·f(x₂)`

For completeness (extension) the paper assigns to `F` the LDF
`g(x₁,x₂) = f(x₁)·f(x₂)`, where `f` is the LDF representing the variable
assignment. We build this *doubled-product* LDF on `F^{d+d}` and prove its
evaluation identity `g(pairPoint x₁ x₂) = f(x₁)·f(x₂)`. -/

/-- The variable `X (Fin.castAdd d i)` reading the first half of `F^{d+d}`,
as a degree-`≤ 1` gluing. -/
theorem MvPolynomial.totalDegree_X_castAdd {F : Type*} [CommSemiring F] [Nontrivial F]
    {d : ℕ} (i : Fin d) :
    (MvPolynomial.X (R := F) (Fin.castAdd d i)).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

/-- The variable `X (Fin.natAdd d i)` reading the second half of `F^{d+d}`. -/
theorem MvPolynomial.totalDegree_X_natAdd {F : Type*} [CommSemiring F] [Nontrivial F]
    {d : ℕ} (i : Fin d) :
    (MvPolynomial.X (R := F) (Fin.natAdd d i)).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

/-- The LDF on `F^{d+d}` reading the first half through `f`. -/
def LDF.firstHalf {F : Type*} [CommSemiring F] [Nontrivial F] {d r : ℕ}
    (f : LDF F d r) : LDF F (d + d) (r * 1) :=
  f.comp (fun i => MvPolynomial.X (Fin.castAdd d i))
    (fun i => MvPolynomial.totalDegree_X_castAdd i)

/-- The LDF on `F^{d+d}` reading the second half through `f`. -/
def LDF.secondHalf {F : Type*} [CommSemiring F] [Nontrivial F] {d r : ℕ}
    (f : LDF F d r) : LDF F (d + d) (r * 1) :=
  f.comp (fun i => MvPolynomial.X (Fin.natAdd d i))
    (fun i => MvPolynomial.totalDegree_X_natAdd i)

@[simp] theorem LDF.firstHalf_eval {F : Type*} [CommSemiring F] [Nontrivial F] {d r : ℕ}
    (f : LDF F d r) (x₁ x₂ : Fin d → F) :
    (f.firstHalf).eval (pairPoint x₁ x₂) = f.eval x₁ := by
  rw [LDF.firstHalf, LDF.comp_eval]
  congr 1
  funext i
  rw [MvPolynomial.eval_X]
  exact Fin.append_left x₁ x₂ i

@[simp] theorem LDF.secondHalf_eval {F : Type*} [CommSemiring F] [Nontrivial F] {d r : ℕ}
    (f : LDF F d r) (x₁ x₂ : Fin d → F) :
    (f.secondHalf).eval (pairPoint x₁ x₂) = f.eval x₂ := by
  rw [LDF.secondHalf, LDF.comp_eval]
  congr 1
  funext i
  rw [MvPolynomial.eval_X]
  exact Fin.append_right x₁ x₂ i

/-- The honest product encoding `g(x₁,x₂) = f(x₁)·f(x₂)` as an LDF on `F^{d+d}`
of degree `≤ r·1 + r·1 = 2r`. -/
def LDF.doubleProduct {F : Type*} [CommSemiring F] [Nontrivial F] {d r : ℕ}
    (f : LDF F d r) : LDF F (d + d) (r * 1 + r * 1) :=
  (f.firstHalf).mul (f.secondHalf)

@[simp] theorem LDF.doubleProduct_eval {F : Type*} [CommSemiring F] [Nontrivial F] {d r : ℕ}
    (f : LDF F d r) (x₁ x₂ : Fin d → F) :
    (f.doubleProduct).eval (pairPoint x₁ x₂) = f.eval x₁ * f.eval x₂ := by
  rw [LDF.doubleProduct, LDF.mul_eval, LDF.firstHalf_eval, LDF.secondHalf_eval]

/-! ### Assembling the `ProductCheckOutput`

We assemble `prodCheckDomain` and `prodCheckSystem` into a `ProductCheckOutput`. The
degree-window bounds are `prodCheckDomain_{lower,upper}_deg_bound`; the dimension bound
`d(F) = 2d = Θ(log^{1−β} n)` of the paper is the hypothesis `hdim`; the core-dependency is the
constant `3` and the active-dependency is `1`. -/

/-- **Product-check output (Lemma 5.6).** Given an input system `Ψ`
with dimension parameter `d` satisfying the degree-window admissibility `hwin`
and the dimension bound `hdim : (2d : ℝ) ≤ Cdim · (log n)^{1−β}`, produce a
`ProductCheckOutput` whose system is `prodCheckSystem`. -/
def prodCheckOutput {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (β : ℝ) (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (Cdim : ℝ) (hdim : ((Ψ.d + Ψ.d : ℕ) : ℝ) ≤ Cdim * (Real.log n) ^ (1 - β)) :
    ProductCheckOutput F n β where
  D := prodCheckDomain F Ψ.d hwin
  Sys := prodCheckSystem Ψ hwin
  active_domain_eq := ⟨Equiv.refl Unit, rfl⟩
  lower_deg_bound := prodCheckDomain_lower_deg_bound F Ψ.d hwin
  upper_deg_bound := prodCheckDomain_upper_deg_bound F Ψ.d hwin
  dim_bound := ⟨Cdim, by simpa using hdim⟩
  core_dep_const := ⟨3, fun e => by rw [prodCheckSystem_coreDep]⟩
  active_dep_one := fun e => by rw [prodCheckSystem_activeDep]

/-! ### Completeness of the product-check (Lemma 5.6, extension direction)

Following DFKRS §5.6 "Completeness": given a satisfying assignment `A` of `Ψ`
that is represented by an LDF `f` (with `f(xᵥ) = A(v)` for every variable `v`
and `f(xI) = 1`), the doubled-product LDF `g(x₁,x₂) = f(x₁)·f(x₂)` satisfies
every equation of the product-check system. -/

section Completeness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [Fintype F] in
/-- When the active LDF is the honest product encoding `g = f·f` of a
representing LDF `f` (with `f(xI) = 1`), the *arithmetized* equation value
equals the *raw* quadratic value `rawEval ψ (fun v => f(xPt v))`. This is the
identity `g(xᵥ,xI) = f(xᵥ)·f(xI) = A(v)` and `g(xᵤ,xᵥ) = f(xᵤ)·f(xᵥ) = A(u)A(v)`
of DFKRS §5.6. -/
theorem arithEval_doubleProduct {k : ℕ} (Ψ : ProductCheckInput F n)
    (f : LDF F Ψ.d k) (hI : f.eval Ψ.xI = 1) (e : Ψ.EqIn) :
    Ψ.arithEval e (f.doubleProduct) =
      Ψ.rawEval e (fun v => f.eval (Ψ.xPt v)) := by
  unfold ProductCheckInput.arithEval ProductCheckInput.rawEval
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [LDF.doubleProduct_eval, hI, mul_one]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [LDF.doubleProduct_eval]

omit [Fintype F] in
/-- The product-test residual vanishes for the honest product encoding `g = f·f`:
`g(x₁,xI)·g(x₂,xI) − g(x₁,x₂) = f(x₁)f(xI)·f(x₂)f(xI) − f(x₁)f(x₂) = 0`
(using `f(xI) = 1`). -/
theorem prodTest_doubleProduct_eq_zero {k : ℕ} (Ψ : ProductCheckInput F n)
    (f : LDF F Ψ.d k) (hI : f.eval Ψ.xI = 1) (x₁ x₂ : Fin Ψ.d → F) :
    (f.doubleProduct).eval (pairPoint x₁ Ψ.xI) *
        (f.doubleProduct).eval (pairPoint x₂ Ψ.xI) -
      (f.doubleProduct).eval (pairPoint x₁ x₂) = 0 := by
  rw [LDF.doubleProduct_eval, LDF.doubleProduct_eval, LDF.doubleProduct_eval, hI]
  ring

/-- **Product-check completeness (Lemma 5.6, extension).** Let `f` be an LDF of
degree `k` representing a satisfying assignment of `Ψ`: `f(xI) = 1`, and the
induced assignment `A v := f(xPt v)` satisfies every equation
(`rawEval e A = 0`). If the doubled-product degree fits the upper-degree window
(`k·1 + k·1 ≤ upperDeg`), then the active assignment `g = (f·f)` together with
any core assignment satisfies *every* equation of `prodCheckSystem Ψ hwin`. -/
theorem prodCheckSystem_complete (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    {k : ℕ} (f : LDF F Ψ.d k)
    (hk : k * 1 + k * 1 ≤ (prodCheckDomain F Ψ.d hwin).upperDeg)
    (hI : f.eval Ψ.xI = 1)
    (hsat : ∀ e : Ψ.EqIn, Ψ.rawEval e (fun v => f.eval (Ψ.xPt v)) = 0)
    (core : Fin 3 → F) :
    ∀ e : (prodCheckSystem Ψ hwin).EqIdx,
      (prodCheckSystem Ψ hwin).evalEq e
        (fun _ : Unit => (f.doubleProduct).ofLE hk) core = 0 := by
  rintro ⟨ψ, ⟨x₁, x₂⟩, ⟨lam0, lam1⟩⟩
  show lam0 * Ψ.arithEval ψ ((f.doubleProduct).ofLE hk) +
      lam1 * (((f.doubleProduct).ofLE hk).eval (pairPoint x₁ Ψ.xI) *
              ((f.doubleProduct).ofLE hk).eval (pairPoint x₂ Ψ.xI)
              - ((f.doubleProduct).ofLE hk).eval (pairPoint x₁ x₂)) = 0
  -- `ofLE` does not change evaluation.
  have harith : Ψ.arithEval ψ ((f.doubleProduct).ofLE hk) =
      Ψ.arithEval ψ (f.doubleProduct) := by
    unfold ProductCheckInput.arithEval
    simp only [LDF.ofLE_eval]
  rw [harith, arithEval_doubleProduct Ψ f hI ψ, hsat ψ]
  simp only [LDF.ofLE_eval]
  rw [prodTest_doubleProduct_eq_zero Ψ f hI x₁ x₂]
  ring

end Completeness

/-! ### The induced reader `f(x) = g(x, xI)` (DFKRS §5.6, Proposition 5.11)

Given the feasible assignment `g : LDF F (d+d) R` to the active domain, the
paper defines `f(x) := g(x, xI)` — an `[R,d]`-LDF — and recovers the input
assignment by `A(v) := f(xᵥ)`. We build this *second-half-restriction* LDF and
its evaluation identity. -/

/-- The gluing `Fin (d+d) → MvPolynomial (Fin d) F` reading the first half as
variables and substituting the second half by the constants `xI`. -/
def restrictSecondHalfGluing {F : Type*} [CommSemiring F] {d : ℕ}
    (xI : Fin d → F) : Fin (d + d) → MvPolynomial (Fin d) F :=
  fun i => Fin.addCases (fun j => MvPolynomial.X j) (fun j => MvPolynomial.C (xI j)) i

theorem restrictSecondHalfGluing_totalDegree {F : Type*} [CommSemiring F]
    [Nontrivial F] {d : ℕ} (xI : Fin d → F) (i : Fin (d + d)) :
    (restrictSecondHalfGluing xI i).totalDegree ≤ 1 := by
  unfold restrictSecondHalfGluing
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left, MvPolynomial.totalDegree_X]
  · rw [Fin.addCases_right, MvPolynomial.totalDegree_C]; exact Nat.zero_le _

/-- The LDF `f(x) = g(x, xI)` on `F^d` of degree `≤ R·1 = R`. -/
def LDF.restrictSecondHalf {F : Type*} [CommSemiring F] [Nontrivial F] {d R : ℕ}
    (g : LDF F (d + d) R) (xI : Fin d → F) : LDF F d (R * 1) :=
  g.comp (restrictSecondHalfGluing xI) (restrictSecondHalfGluing_totalDegree xI)

@[simp] theorem LDF.restrictSecondHalf_eval {F : Type*} [CommSemiring F]
    [Nontrivial F] {d R : ℕ} (g : LDF F (d + d) R) (xI : Fin d → F) (x : Fin d → F) :
    (g.restrictSecondHalf xI).eval x = g.eval (pairPoint x xI) := by
  rw [LDF.restrictSecondHalf, LDF.comp_eval]
  congr 1
  funext i
  unfold restrictSecondHalfGluing pairPoint
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left, MvPolynomial.eval_X, Fin.append_left]
  · rw [Fin.addCases_right, MvPolynomial.eval_C, Fin.append_right]

/-! ### Soundness of the product-check (Proposition 5.11 / Eq. 5.12)

This is the restriction direction. Let `g : LDF F (d+d) R` be a feasible assignment to the
active domain, and `f := g(·, xI)` the induced reader. The honest product encoding is
`f₁₂ := f·f` (the `doubleProduct` of `f`). The product-test residual at `(x₁,x₂)` vanishes
exactly when `g(x₁,x₂) = f(x₁)f(x₂)`, i.e. when `g.eval x = f₁₂.eval x` at
`x = pairPoint x₁ x₂`. By `prodCheck_soundness` (Schwartz–Zippel, comparing the
`O(|F|^{-3/4})` disagreement bound with the `|F|^{-5/8}` pass fraction), passing on at least a
`|F|^{-5/8}` fraction forces equality everywhere. Hence the recovered assignment
`A(v) := f(xᵥ)` satisfies `g(xᵤ,xᵥ) = A(u)·A(v)` and `g(xᵥ,xI) = A(v)·g(xI,xI)`. -/

/-- **Product-check soundness — Proposition 5.11 (Eq. 5.14).** Let `g` be a
feasible assignment LDF to the active domain `F^{d+d}`, lifted to degree
`R' := (R·1)·1 + (R·1)·1` (the `2r(F)` bound of Eq. (5.12)). Set
`f := g(·, xI)` (degree `R·1`). If the field is large enough
(`2 < |F|^{1/8}`), the degree fits the `2·|F|^{1/4}` window
(`(R' : ℝ) ≤ 2·|F|^{1/4}`), and the product-test holds — i.e. `g` agrees with
the honest encoding `f₁₂ = f·f` — on at least an `|F|^{-5/8}` fraction of points
`x : F^{d+d}`, then `g(x₁,x₂) = f(x₁)·f(x₂)` for every `(x₁,x₂)`. -/
theorem prodCheck_prop511 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {d R : ℕ} (g : LDF F (d + d) R) (xI : Fin d → F)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hR : (((R * 1) * 1 + (R * 1) * 1 : ℕ) : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4))
    (hsat : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
      Probability.eventProb (fun x : Fin (d + d) → F =>
        (g.ofLE (Nat.le_refl _)).eval x =
          ((g.restrictSecondHalf xI).doubleProduct).eval x)) :
    ∀ x₁ x₂ : Fin d → F,
      g.eval (pairPoint x₁ x₂) =
        g.eval (pairPoint x₁ xI) * g.eval (pairPoint x₂ xI) := by
  -- Lift `g` to the common degree `R'` and apply `prodCheck_soundness`.
  set R' := (R * 1) * 1 + (R * 1) * 1 with hR'
  have hgR : (R : ℕ) ≤ R' := by rw [hR']; omega
  have hsound :=
    prodCheck_soundness (g.ofLE hgR)
      ((g.restrictSecondHalf xI).doubleProduct) hcard
      (by simpa using hR)
      (by
        -- The agreement event for `g.ofLE hgR` is the same set as for
        -- `g.ofLE (le_refl _)` since `ofLE` preserves evaluation.
        have hev :
            (fun x : Fin (d + d) → F =>
              (g.ofLE hgR).eval x =
                ((g.restrictSecondHalf xI).doubleProduct).eval x) =
            (fun x : Fin (d + d) → F =>
              (g.ofLE (Nat.le_refl _)).eval x =
                ((g.restrictSecondHalf xI).doubleProduct).eval x) := by
          funext x; simp only [LDF.ofLE_eval]
        rw [hev]; exact hsat)
  intro x₁ x₂
  have hx := hsound (pairPoint x₁ x₂)
  rw [LDF.ofLE_eval, LDF.doubleProduct_eval, LDF.restrictSecondHalf_eval,
      LDF.restrictSecondHalf_eval] at hx
  exact hx

/-- **Recovered-assignment consistency** (Proposition 5.11 conclusion). Under the
hypotheses of `prodCheck_prop511`, the recovered input assignment
`A(v) := g(xPt v, xI)` makes the *arithmetized* value of every input equation `ψ`
equal to its *raw* value: `arithEval ψ g = rawEval ψ A`. Hence whenever the
arithmetized copy of `ψ` is satisfied by `g` (`arithEval ψ g = 0`), the input
equation `ψ` is satisfied by `A` (`rawEval ψ A = 0`). -/
theorem prodCheck_arithEval_eq_rawEval {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n)
    (g : LDF F (Ψ.d + Ψ.d) R)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hR : (((R * 1) * 1 + (R * 1) * 1 : ℕ) : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4))
    (hsat : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
      Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
        (g.ofLE (Nat.le_refl _)).eval x =
          ((g.restrictSecondHalf Ψ.xI).doubleProduct).eval x))
    (e : Ψ.EqIn) :
    Ψ.arithEval e g =
      Ψ.rawEval e (fun v => g.eval (pairPoint (Ψ.xPt v) Ψ.xI)) := by
  have hconsist := prodCheck_prop511 g Ψ.xI hcard hR hsat
  unfold ProductCheckInput.arithEval ProductCheckInput.rawEval
  congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [hconsist (Ψ.xPt (Ψ.varMap e u)) (Ψ.xPt (Ψ.varMap e v))]

/-! ### The input system `Ψ` as a `RestrictedEqSystem`

We model the raw input quadratic system `Ψ` as a `RestrictedEqSystem` with no
active domains, core variables `Fin n`, and equation set `Ψ.EqIn`; the equation
value is the raw quadratic form `rawEval`. A satisfying assignment is then a
variable assignment `A : Fin n → F` with `rawEval e A = 0` for all `e`. This is
the `Ψ = Ψ₀` of DFKRS §5.6, the input to the product-check algorithm. -/

/-- The input quadratic system `Ψ` as a `RestrictedEqSystem`: empty active
domains, core variables `Fin n`, equations `Ψ.EqIn` valued by `rawEval`. -/
@[reducible] def prodCheckInputSystem {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n) : RestrictedEqSystem F where
  ActIdx := Empty
  activeDomain := fun e => Empty.elim e
  CoreIdx := Fin n
  EqIdx := Ψ.EqIn
  evalEq := fun e _active core => Ψ.rawEval e core
  activeDep := fun _ => 0
  coreDep := fun _ => n

instance prodCheckInputSystem.instFintypeEqIdx {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) [Fintype Ψ.EqIn] :
    Fintype (prodCheckInputSystem Ψ).EqIdx :=
  inferInstanceAs (Fintype Ψ.EqIn)

@[simp] theorem prodCheckInputSystem_evalEq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (Ψ : ProductCheckInput F n) (e : Ψ.EqIn)
    (active : ∀ i : (prodCheckInputSystem Ψ).ActIdx,
      LDF F ((prodCheckInputSystem Ψ).activeDomain i).dim
        ((prodCheckInputSystem Ψ).activeDomain i).upperDeg)
    (core : Fin n → F) :
    (prodCheckInputSystem Ψ).evalEq e active core = Ψ.rawEval e core := rfl

/-! ### Extension and restriction (Lemma 5.6 / Proposition 5.4)

The two halves of the gap-preserving property of DFKRS §5.6. Both are phrased
at the level of the systems `prodCheckInputSystem`/`prodCheckSystem`.

* **Extension** (completeness): a satisfying assignment of the input, *together
  with its representing LDF* `f` (the "good assignment to `F`" of §5.6, which the
  algorithm constructs by polynomial interpolation), lifts to an assignment of
  the output satisfying *every* equation.
* **Restriction** (soundness): a feasible output assignment `g` passing the
  product-tests on a `≥ |F|^{-5/8}` fraction yields, for each input equation `ψ`
  whose arithmetized copy `g` satisfies, a recovered assignment satisfying `ψ`.
  This is the fraction-preserving statement of Proposition 5.11, not the stronger
  form in which every input equation is satisfied, which the paper does not claim. -/

/-- **Product-check extension (Lemma 5.6, completeness).** A satisfying input
assignment `A` of `prodCheckInputSystem Ψ`, represented by an LDF `f` of degree
`k` with `f(xI) = 1` and `f(xPt v) = A v` for all `v` (and degree fitting the
window `k·1 + k·1 ≤ r(F)`), lifts to an output assignment of
`prodCheckSystem Ψ hwin` satisfying *every* equation. -/
theorem prodCheck_extension {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a_in : (prodCheckInputSystem Ψ).Assignment)
    (h_in_sat : ∀ e, a_in.satisfies (prodCheckInputSystem Ψ) e)
    {k : ℕ} (f : LDF F Ψ.d k)
    (hk : k * 1 + k * 1 ≤ (prodCheckDomain F Ψ.d hwin).upperDeg)
    (hI : f.eval Ψ.xI = 1)
    (hrep : ∀ v, f.eval (Ψ.xPt v) = a_in.core v) :
    ∃ a_out : (prodCheckSystem Ψ hwin).Assignment,
      ∀ e, a_out.satisfies (prodCheckSystem Ψ hwin) e := by
  refine ⟨{ active := fun _ : Unit => (f.doubleProduct).ofLE hk
            core := fun _ => 0 }, ?_⟩
  intro e
  have hsat : ∀ e : Ψ.EqIn, Ψ.rawEval e (fun v => f.eval (Ψ.xPt v)) = 0 := by
    intro e'
    have := h_in_sat e'
    rw [RestrictedEqSystem.Assignment.satisfies, prodCheckInputSystem_evalEq] at this
    rw [show (fun v => f.eval (Ψ.xPt v)) = a_in.core from funext hrep]
    exact this
  exact prodCheckSystem_complete Ψ hwin f hk hI hsat (fun _ => 0) e

/-- **Product-check restriction (Proposition 5.11, soundness).** Let `g` be a
feasible output assignment whose product-tests pass on a `≥ |F|^{-5/8}` fraction
(field large enough, degree in window). Then the recovered input assignment
`A(v) := g(xPt v, xI)` satisfies *every input equation `ψ` whose arithmetized
copy `g` makes vanish*. In particular, if `g` satisfies the pure ψ-copy
(coefficients `λ₀ = 1, λ₁ = 0`) of `prodCheckSystem` for an equation `ψ`, then
`A` satisfies `ψ` in `Ψ`. -/
theorem prodCheck_restriction {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (Ψ : ProductCheckInput F n) {R : ℕ}
    (g : LDF F (Ψ.d + Ψ.d) R)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hR : (((R * 1) * 1 + (R * 1) * 1 : ℕ) : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4))
    (hsat : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
      Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
        (g.ofLE (Nat.le_refl _)).eval x =
          ((g.restrictSecondHalf Ψ.xI).doubleProduct).eval x))
    (e : Ψ.EqIn) (hψ : Ψ.arithEval e g = 0) :
    Ψ.rawEval e (fun v => g.eval (pairPoint (Ψ.xPt v) Ψ.xI)) = 0 := by
  rw [← prodCheck_arithEval_eq_rawEval Ψ g hcard hR hsat e]
  exact hψ

/-! ### System-level extension/restriction at the `satFrac` level (Lemma 3.1)

The product-check completeness and soundness at the
`RestrictedEqSystem.Assignment.satFrac` level:

* **Completeness** (`prodCheckSystem_satFrac_one_of_inputComplete`): a
  fully-satisfying input assignment of `prodCheckInputSystem Ψ`, represented by
  an LDF `f`, lifts (via `prodCheck_extension`) to an output assignment of
  `prodCheckSystem Ψ hwin` with `satFrac = 1`.
* **Restriction** (`prodCheck_restriction`, above): a feasible output
  assignment `g` passing the product-tests on `≥ |F|^{-5/8}` and satisfying the
  pure-ψ copy of an equation recovers an input assignment satisfying that
  equation. -/

section SystemLevel

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- The `prodCheckSystem` has a nonempty equation set whenever the input
equation set is nonempty (`F` is always nonempty, so the point/coefficient
factors are too). -/
theorem prodCheckSystem_card_ne_zero (Ψ : ProductCheckInput F n) [Fintype Ψ.EqIn]
    [Nonempty Ψ.EqIn] (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊) :
    Fintype.card (prodCheckSystem Ψ hwin).EqIdx ≠ 0 := by
  have : Nonempty (Fin Ψ.d → F) := ⟨fun _ => 0⟩
  show Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F)) × (F × F)) ≠ 0
  exact Fintype.card_ne_zero

/-- **System-level completeness of the product-check (Lemma 3.1).** Given a
representing LDF `f` for a fully-satisfying input assignment, the output
`prodCheckSystem Ψ hwin` has an assignment with `satFrac = 1`. -/
theorem prodCheckSystem_satFrac_one_of_inputComplete (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a_in : (prodCheckInputSystem Ψ).Assignment)
    (h_in_sat : ∀ e, a_in.satisfies (prodCheckInputSystem Ψ) e)
    {k : ℕ} (f : LDF F Ψ.d k)
    (hk : k * 1 + k * 1 ≤ (prodCheckDomain F Ψ.d hwin).upperDeg)
    (hI : f.eval Ψ.xI = 1)
    (hrep : ∀ v, f.eval (Ψ.xPt v) = a_in.core v) :
    ∃ a_out : (prodCheckSystem Ψ hwin).Assignment, a_out.satFrac = 1 := by
  classical
  obtain ⟨a_out, ha_out⟩ := prodCheck_extension Ψ hwin a_in h_in_sat f hk hI hrep
  refine ⟨a_out, ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [dite_eq_right (prodCheckSystem_card_ne_zero Ψ hwin)]
  have hall : ((Finset.univ : Finset (prodCheckSystem Ψ hwin).EqIdx).filter
      (fun e => (prodCheckSystem Ψ hwin).evalEq e a_out.active a_out.core = 0))
      = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro e _
    exact ha_out e
  rw [hall, Finset.card_univ, div_self (by exact_mod_cast prodCheckSystem_card_ne_zero Ψ hwin)]

/-! ### The `(λ₀,λ₁)`-marginalization of `satFrac` (DFKRS §5.6 counting)

These lemmas establish, for `prodCheckSystem`, that the number of
satisfied equations factors over the uniform `(λ₀,λ₁) ∈ F²` coordinate using the
`F²`-kernel count `lin2_kernel_card`. The upshot
(`prodCheckSystem_satFrac_marginalize`) is the *exact* identity

`satFrac = P[(A,B)=0] · (1 − 1/|F|) + 1/|F|`,

where `P[(A,B)=0]` is the fraction of `(ψ,x₁,x₂)` with both `A = arithEval ψ g`
and `B = prodTestResidual g x₁ x₂` zero. This isolates the §5.6 heavy-codeword
fraction with no further assumptions. -/

/-- The number of satisfied equations of `prodCheckSystem` marginalizes over the
`(λ₀,λ₁)` factor: it equals the sum over `(ψ,x₁,x₂)` of the `F²`-kernel count of
the linear form `λ₀·(arithEval ψ g) + λ₁·(prodTestResidual g x₁ x₂)`. -/
theorem prodCheckSystem_sat_card_marginalize (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    ((Finset.univ : Finset (prodCheckSystem Ψ hwin).EqIdx).filter
      (fun e => (prodCheckSystem Ψ hwin).evalEq e a'.active a'.core = 0)).card =
    ∑ t : Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F)),
      (if Ψ.arithEval t.1 (a'.active ()) = 0 ∧
            Ψ.prodTestResidual (a'.active ()) t.2.1 t.2.2 = 0
        then Fintype.card F * Fintype.card F else Fintype.card F) := by
  classical
  rw [Finset.card_filter]
  show (∑ e : Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F)) × (F × F),
      _) = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro psi _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pts _
  rw [← lin2_kernel_card (Ψ.arithEval psi (a'.active ()))
        (Ψ.prodTestResidual (a'.active ()) pts.1 pts.2)]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro lam _
  -- the equation value at `(psi, pts, lam)` is the linear form `λ₀·A + λ₁·B`.
  rfl

/-- The §5.6 **heavy-codeword set**: the `(ψ,x₁,x₂)` for which *both* the
arithmetized value `A = arithEval ψ g` and the product-test residual
`B = prodTestResidual g x₁ x₂` vanish. -/
def prodCheckHeavy (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) [Fintype Ψ.EqIn] :
    Finset (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) :=
  (Finset.univ).filter (fun t => Ψ.arithEval t.1 (a'.active ()) = 0 ∧
    Ψ.prodTestResidual (a'.active ()) t.2.1 t.2.2 = 0)

/-- The marginalized satisfied-count in closed form:
`#sat = q·(H·q + N − H)` where `q = |F|`, `N = #(EqIn × pts)`,
`H = #heavy`. (Each heavy `t` contributes `q²` accepting `(λ₀,λ₁)`; each
non-heavy `t` contributes `q`.) -/
theorem prodCheckSystem_sat_card_eq (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    ((Finset.univ : Finset (prodCheckSystem Ψ hwin).EqIdx).filter
      (fun e => (prodCheckSystem Ψ hwin).evalEq e a'.active a'.core = 0)).card =
    (prodCheckHeavy Ψ hwin a').card * (Fintype.card F * Fintype.card F) +
      (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) -
        (prodCheckHeavy Ψ hwin a').card) * Fintype.card F := by
  classical
  rw [prodCheckSystem_sat_card_marginalize]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  rw [prodCheckHeavy]
  congr 2
  · have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F)))))
      (p := fun t => Ψ.arithEval t.1 (a'.active ()) = 0 ∧
        Ψ.prodTestResidual (a'.active ()) t.2.1 t.2.2 = 0)
    rw [Finset.card_univ] at h
    omega

/-- Pure arithmetic core of the `λ`-averaging identity: for reals `q,N > 0` and
`H ≤ N`, `(H·q² + (N−H)·q)/(N·q²) = (H/N)·(1−1/q) + 1/q`. -/
theorem lambda_avg_arith (q N H : ℝ) (hq : q ≠ 0) (hN : N ≠ 0) :
    (H * (q * q) + (N - H) * q) / (N * (q * q)) =
      H / N * (1 - 1 / q) + 1 / q := by
  field_simp
  ring

/-- **The `(λ₀,λ₁)`-averaging identity for `satFrac` (DFKRS §5.6, exact form).**
With `q := |F|`, `N := #(EqIn × pts)`, and `heavyFrac := #heavy / N`, the
satisfied-fraction of `prodCheckSystem` is

`satFrac = heavyFrac · (1 − 1/q) + 1/q`.

The probability `heavyFrac = P[(A,B)=0]` is the §5.6 heavy-codeword
fraction (both `arithEval` and `prodTestResidual` vanish). The identity holds
without further assumptions. -/
theorem prodCheckSystem_satFrac_marginalize (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    a'.satFrac =
      ((prodCheckHeavy Ψ hwin a').card : ℝ) /
        (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ)
          * (1 - 1 / (Fintype.card F : ℝ))
        + 1 / (Fintype.card F : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hqne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hqpos
  have hNpos : 0 < Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) := by
    have : Nonempty (Fin Ψ.d → F) := ⟨fun _ => 0⟩; exact Fintype.card_pos
  have hNne : (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) ≠ 0 := by
    exact_mod_cast hNpos.ne'
  have hHle : (prodCheckHeavy Ψ hwin a').card ≤
      Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) := by
    rw [← Finset.card_univ, prodCheckHeavy]; exact Finset.card_filter_le _ _
  -- the total number of equations is `N · q²`.
  have htot : Fintype.card (prodCheckSystem Ψ hwin).EqIdx =
      Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) *
        (Fintype.card F * Fintype.card F) := by
    show Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F)) × (F × F)) =
      Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) * (Fintype.card F * Fintype.card F)
    simp only [Fintype.card_prod]; ring
  have htotne : (Fintype.card (prodCheckSystem Ψ hwin).EqIdx : ℝ) ≠ 0 := by
    rw [htot]; push_cast; positivity
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [dite_eq_right (by exact_mod_cast htotne)]
  rw [prodCheckSystem_sat_card_eq Ψ hwin a']
  rw [htot]
  -- numerator = H·q² + (N − H)·q ; denominator = N·q²
  have hsub : (((Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) -
      (prodCheckHeavy Ψ hwin a').card : ℕ)) : ℝ) =
      (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) -
        ((prodCheckHeavy Ψ hwin a').card : ℝ) := by
    rw [Nat.cast_sub hHle]
  push_cast [hsub]
  rw [lambda_avg_arith (Fintype.card F : ℝ)
    (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ)
    ((prodCheckHeavy Ψ hwin a').card : ℝ) hqne hNne]

/-- **The threshold consequence of `satFrac > 2/|F|` (DFKRS §5.6).** By the exact
`λ`-averaging identity, `satFrac > 2/|F|` forces the heavy-codeword fraction
`heavyFrac := #heavy / N` to exceed `(1/|F|)/(1 − 1/|F|)`. This lower bound is of order
`|F|^{-1}`, weaker than the `|F|^{-5/8}` pass fraction that `prodCheck_restriction` requires;
the next section therefore assumes a stronger threshold on `satFrac`. -/
theorem prodCheckSystem_heavyFrac_gt_of_satFrac_gt (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment)
    (hgt : 2 / (Fintype.card F : ℝ) < a'.satFrac)
    (hF : 1 < (Fintype.card F : ℝ)) :
    (1 / (Fintype.card F : ℝ)) / (1 - 1 / (Fintype.card F : ℝ)) <
      ((prodCheckHeavy Ψ hwin a').card : ℝ) /
        (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hone : 0 < 1 - 1 / (Fintype.card F : ℝ) := by
    have : 1 / (Fintype.card F : ℝ) < 1 := by
      rw [div_lt_one hqpos]; exact hF
    linarith
  rw [prodCheckSystem_satFrac_marginalize Ψ hwin a'] at hgt
  -- Rearrange `2/q < heavyFrac·(1−1/q) + 1/q`.
  set hf := ((prodCheckHeavy Ψ hwin a').card : ℝ) /
    (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) with hhf
  rw [div_lt_iff₀ hone]
  have h2q : (2 : ℝ) / (Fintype.card F : ℝ) - 1 / (Fintype.card F : ℝ) =
      1 / (Fintype.card F : ℝ) := by ring
  nlinarith [hgt, h2q]

/-! ### The `|F|^{-5/8}` heavy-codeword threshold

These lemmas work from the heavyFrac-threshold hypothesis
`satFrac > |F|^{-5/8}·(1 − 1/|F|) + 1/|F|` (the image of `heavyFrac = |F|^{-5/8}`
under the `λ`-averaging identity). Since `|F|^{-5/8} ≫ |F|^{-1}`, this is a stronger
hypothesis than the `2/|F|` threshold of `prodCheckSystem_heavyFrac_gt_of_satFrac_gt`. From it:

1. (`prodCheckSystem_heavyFrac_gt58_of_satFrac_gt`) `heavyFrac > |F|^{-5/8}`;
2. (`prodCheckHeavy_le_prodTest_marginal`) `heavyFrac ≤` the prodTest-only
   marginal fraction (drop the `arithEval` conjunct; `prodTestResidual` does not
   depend on the `ψ`-coordinate, so the `EqIn`-factor cancels);
3. (`prodTest_marginal_eq_passFraction_eventProb`) that marginal equals the
   product-test pass-fraction `eventProb_{x:F^{d+d}}[g.eval x = (…doubleProduct).eval x]`.

Chaining: `|F|^{-5/8} < pass-fraction`, which is the `hsat` hypothesis of
`prodCheck_restriction`/`prodCheck_prop511`. -/

/-- **heavyFrac > |F|^{-5/8} from the heavyFrac-threshold.** The
`|F|^{-5/8}`-analogue of `prodCheckSystem_heavyFrac_gt_of_satFrac_gt`: from the
hypothesis `|F|^{-5/8}·(1 − 1/|F|) + 1/|F| < satFrac`, the
`λ`-averaging identity forces `|F|^{-5/8} < heavyFrac`. -/
theorem prodCheckSystem_heavyFrac_gt58_of_satFrac_gt (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment)
    (hgt : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) * (1 - 1 / (Fintype.card F : ℝ))
        + 1 / (Fintype.card F : ℝ) < a'.satFrac)
    (hF : 1 < (Fintype.card F : ℝ)) :
    (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) <
      ((prodCheckHeavy Ψ hwin a').card : ℝ) /
        (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) := by
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hone : 0 < 1 - 1 / (Fintype.card F : ℝ) := by
    have : 1 / (Fintype.card F : ℝ) < 1 := by
      rw [div_lt_one hqpos]; exact hF
    linarith
  rw [prodCheckSystem_satFrac_marginalize Ψ hwin a'] at hgt
  set hf := ((prodCheckHeavy Ψ hwin a').card : ℝ) /
    (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) with hhf
  set t := (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) with ht
  -- Cancel `1/q` and divide by `1 − 1/q > 0`, with `t = |F|^{-5/8}`.
  have hlt : t * (1 - 1 / (Fintype.card F : ℝ)) < hf * (1 - 1 / (Fintype.card F : ℝ)) := by
    linarith [hgt]
  exact lt_of_mul_lt_mul_right (by linarith [hlt]) (le_of_lt hone)

/-- **heavyFrac ≤ the prodTest-only marginal fraction.** The
heavy-codeword set filters on `arithEval = 0 ∧ prodTest = 0`; dropping the
`arithEval` conjunct can only enlarge the count. Since `prodTestResidual` does
not depend on the `ψ`-coordinate, `#{(ψ,x₁,x₂): prodTest = 0} = |EqIn|·#{(x₁,x₂):
prodTest = 0}`; dividing by `N = |EqIn|·|F^d|²` gives
`heavyFrac ≤ P_{(x₁,x₂)}[prodTestResidual g x₁ x₂ = 0]`. -/
theorem prodCheckHeavy_le_prodTest_marginal (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    ((prodCheckHeavy Ψ hwin a').card : ℝ) /
        (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) ≤
      (((Finset.univ : Finset ((Fin Ψ.d → F) × (Fin Ψ.d → F))).filter
          (fun p => Ψ.prodTestResidual (a'.active ()) p.1 p.2 = 0)).card : ℝ) /
        (Fintype.card ((Fin Ψ.d → F) × (Fin Ψ.d → F)) : ℝ) := by
  classical
  have : Nonempty (Fin Ψ.d → F) := ⟨fun _ => 0⟩
  -- The prodTest-only filter on `EqIn × pts` factors as `EqIn × (pts-filter)`.
  set Pt := (Finset.univ : Finset ((Fin Ψ.d → F) × (Fin Ψ.d → F))).filter
    (fun p => Ψ.prodTestResidual (a'.active ()) p.1 p.2 = 0) with hPt
  -- The joint filter (both conjuncts) sits inside `EqIn ×ˢ Pt`.
  have hsubset : prodCheckHeavy Ψ hwin a' ⊆ (Finset.univ ×ˢ Pt) := by
    intro t ht
    rw [prodCheckHeavy, Finset.mem_filter] at ht
    rw [Finset.mem_product]
    exact ⟨Finset.mem_univ _, by rw [hPt, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ht.2.2⟩⟩
  have hcard_le : (prodCheckHeavy Ψ hwin a').card ≤ (Finset.univ ×ˢ Pt).card :=
    Finset.card_le_card hsubset
  rw [Finset.card_product, Finset.card_univ] at hcard_le
  -- N = |EqIn|·|pts|.
  have hN : (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) =
      (Fintype.card Ψ.EqIn : ℝ) * (Fintype.card ((Fin Ψ.d → F) × (Fin Ψ.d → F)) : ℝ) := by
    rw [Fintype.card_prod]; push_cast; ring
  have hEqpos : (0 : ℝ) < (Fintype.card Ψ.EqIn : ℝ) := by exact_mod_cast Fintype.card_pos
  have hPtpos : (0 : ℝ) < (Fintype.card ((Fin Ψ.d → F) × (Fin Ψ.d → F)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [hN]
  rw [div_le_div_iff₀ (by positivity) hPtpos]
  have hcard_le' : ((prodCheckHeavy Ψ hwin a').card : ℝ) ≤
      (Fintype.card Ψ.EqIn : ℝ) * (Pt.card : ℝ) := by exact_mod_cast hcard_le
  nlinarith [hcard_le', hEqpos, hPtpos, Nat.cast_nonneg (α := ℝ) (Pt.card)]

/-- **The prodTest marginal equals the product-test pass-fraction `eventProb`.**
`prodTestResidual g x₁ x₂ = 0 ⟺ g.eval(pairPoint x₁ x₂) = (g.restrictSecondHalf
xI).doubleProduct.eval(pairPoint x₁ x₂)` (by `restrictSecondHalf_eval` +
`doubleProduct_eval`). Reindexing `(x₁,x₂) ↦ pairPoint x₁ x₂` by `Fin.appendEquiv`
(a bijection `(F^d)² ≃ F^{d+d}`) identifies the `(x₁,x₂)`-marginal fraction with
the uniform pass-fraction `eventProb_{x:F^{d+d}}[g.eval x = (…).eval x]`. -/
theorem prodTest_marginal_eq_passFraction_eventProb (Ψ : ProductCheckInput F n)
    {R : ℕ} (g : LDF F (Ψ.d + Ψ.d) R) :
    (((Finset.univ : Finset ((Fin Ψ.d → F) × (Fin Ψ.d → F))).filter
        (fun p => Ψ.prodTestResidual g p.1 p.2 = 0)).card : ℝ) /
      (Fintype.card ((Fin Ψ.d → F) × (Fin Ψ.d → F)) : ℝ) =
    Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
      g.eval x = ((g.restrictSecondHalf Ψ.xI).doubleProduct).eval x) := by
  classical
  -- Pointwise: prodTestResidual g x₁ x₂ = 0 ⟺ g.eval(pp) = doubleProduct.eval(pp).
  have hpt : ∀ p : (Fin Ψ.d → F) × (Fin Ψ.d → F),
      (Ψ.prodTestResidual g p.1 p.2 = 0) ↔
        (g.eval (pairPoint p.1 p.2) =
          ((g.restrictSecondHalf Ψ.xI).doubleProduct).eval (pairPoint p.1 p.2)) := by
    intro p
    rw [LDF.doubleProduct_eval, LDF.restrictSecondHalf_eval, LDF.restrictSecondHalf_eval]
    unfold ProductCheckInput.prodTestResidual
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  -- Reindex the eventProb over `F^{d+d}` by `Fin.appendEquiv Ψ.d Ψ.d`.
  have hequiv := DHK.eventProb_comp_equiv (Fin.appendEquiv Ψ.d Ψ.d)
    (fun x : Fin (Ψ.d + Ψ.d) → F =>
      g.eval x = ((g.restrictSecondHalf Ψ.xI).doubleProduct).eval x)
  rw [← hequiv]
  -- `(appendEquiv d d) p = pairPoint p.1 p.2`.
  have happ : ∀ p : (Fin Ψ.d → F) × (Fin Ψ.d → F),
      (Fin.appendEquiv Ψ.d Ψ.d) p = pairPoint p.1 p.2 := by
    intro p; rfl
  rw [DHK.eventProb_eq_card_filter_div]
  congr 3
  apply Finset.filter_congr
  intro p _
  rw [happ p]
  exact hpt p

/-- **Pass-fraction ≥ |F|^{-5/8} from the heavyFrac-threshold.** Chaining
`prodCheckSystem_heavyFrac_gt58_of_satFrac_gt` (heavyFrac > |F|^{-5/8}),
`prodCheckHeavy_le_prodTest_marginal` (heavyFrac ≤ prodTest-marginal), and
`prodTest_marginal_eq_passFraction_eventProb` (marginal = pass-fraction `eventProb`):
the hypothesis `satFrac > |F|^{-5/8}·(1−1/|F|) + 1/|F|` forces the product-test
pass-fraction `≥ |F|^{-5/8}`. This is the `hsat` hypothesis of
`prodCheck_restriction`/`prodCheck_prop511`, derived from the `λ`-averaging identity. -/
theorem prodCheckSystem_passFraction_ge58_of_satFrac_gt (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment)
    (hgt : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) * (1 - 1 / (Fintype.card F : ℝ))
        + 1 / (Fintype.card F : ℝ) < a'.satFrac)
    (hF : 1 < (Fintype.card F : ℝ)) :
    (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
      Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
        (a'.active ()).eval x =
          (((a'.active ()).restrictSecondHalf Ψ.xI).doubleProduct).eval x) := by
  have h1 := prodCheckSystem_heavyFrac_gt58_of_satFrac_gt Ψ hwin a' hgt hF
  have h2 := prodCheckHeavy_le_prodTest_marginal Ψ hwin a'
  have h3 := prodTest_marginal_eq_passFraction_eventProb Ψ (a'.active ())
  -- |F|^{-5/8} < heavyFrac ≤ prodTest-marginal = pass-fraction.
  rw [h3] at h2
  exact le_of_lt (lt_of_lt_of_le h1 h2)

/-! ### The §3.7 Ω-accounting for the recovered assignment

The recovered `A` satisfies an `Ω(|F|^{-5/8})` fraction of `Ψ`'s input equations.

The §5.6 heavy set is a product: `arithEval t.1 g` reads only the `ψ`-coordinate
`t.1`, and `prodTestResidual g t.2.1 t.2.2` reads only the points `t.2`. So

  `prodCheckHeavy = arithSet ×ˢ prodSet`,

with `arithSet := {ψ : arithEval ψ g = 0}` and `prodSet := {(x₁,x₂) :
prodTestResidual g x₁ x₂ = 0}`. Hence `heavyFrac = arithFrac · prodFrac`, and
since `prodFrac ≤ 1`, `arithFrac ≥ heavyFrac`. With `heavyFrac > |F|^{-5/8}`
this gives `arithFrac > |F|^{-5/8}`: the §3.7 satisfied-fraction of `Ψ`'s
input equations under the recovered `A`. -/

/-- The `ψ`-only arithmetization set: input equations whose arithmetized copy
under the active LDF `g := a'.active ()` vanishes. -/
def prodCheckArithSet (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) [Fintype Ψ.EqIn] :
    Finset Ψ.EqIn :=
  (Finset.univ).filter (fun ψ => Ψ.arithEval ψ (a'.active ()) = 0)

/-- The points-only product-test set: points `(x₁,x₂)` whose product-test
residual under `g := a'.active ()` vanishes. -/
def prodCheckProdSet (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) [Fintype Ψ.EqIn] :
    Finset ((Fin Ψ.d → F) × (Fin Ψ.d → F)) :=
  (Finset.univ).filter (fun p => Ψ.prodTestResidual (a'.active ()) p.1 p.2 = 0)

/-- **§3.7, step A: separability of the heavy set.** Because `arithEval` reads
only the `ψ`-coordinate and `prodTestResidual` only the points, the heavy set is
exactly the product `arithSet ×ˢ prodSet`. -/
theorem prodCheckHeavy_eq_product (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    prodCheckHeavy Ψ hwin a' =
      (prodCheckArithSet Ψ hwin a') ×ˢ (prodCheckProdSet Ψ hwin a') := by
  classical
  ext t
  rw [prodCheckHeavy, prodCheckArithSet, prodCheckProdSet, Finset.mem_filter,
    Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨_, harith, hprod⟩
    exact ⟨⟨Finset.mem_univ _, harith⟩, ⟨Finset.mem_univ _, hprod⟩⟩
  · rintro ⟨⟨_, harith⟩, ⟨_, hprod⟩⟩
    exact ⟨Finset.mem_univ _, harith, hprod⟩

/-- **§3.7, step B: card factorization.** `#heavy = #arithSet · #prodSet`. -/
theorem prodCheckHeavy_card_eq (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    (prodCheckHeavy Ψ hwin a').card =
      (prodCheckArithSet Ψ hwin a').card * (prodCheckProdSet Ψ hwin a').card := by
  rw [prodCheckHeavy_eq_product, Finset.card_product]

/-- **§3.7, step C: `arithFrac ≥ heavyFrac`.** Since `heavyFrac = arithFrac ·
prodFrac` and `prodFrac ∈ [0,1]`, the arithmetization fraction dominates the
heavy-codeword fraction. -/
theorem prodCheckArithFrac_ge_heavyFrac (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    ((prodCheckHeavy Ψ hwin a').card : ℝ) /
        (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) ≤
      ((prodCheckArithSet Ψ hwin a').card : ℝ) / (Fintype.card Ψ.EqIn : ℝ) := by
  classical
  have : Nonempty (Fin Ψ.d → F) := ⟨fun _ => 0⟩
  have hEqpos : (0 : ℝ) < (Fintype.card Ψ.EqIn : ℝ) := by exact_mod_cast Fintype.card_pos
  have hPtpos : (0 : ℝ) < (Fintype.card ((Fin Ψ.d → F) × (Fin Ψ.d → F)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- `prodSet.card ≤ |pts|`.
  have hprodle : (prodCheckProdSet Ψ hwin a').card ≤
      Fintype.card ((Fin Ψ.d → F) × (Fin Ψ.d → F)) := by
    rw [← Finset.card_univ, prodCheckProdSet]; exact Finset.card_filter_le _ _
  have hprodle' : ((prodCheckProdSet Ψ hwin a').card : ℝ) ≤
      (Fintype.card ((Fin Ψ.d → F) × (Fin Ψ.d → F)) : ℝ) := by exact_mod_cast hprodle
  -- `N = |EqIn|·|pts|`.
  have hN : (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) =
      (Fintype.card Ψ.EqIn : ℝ) * (Fintype.card ((Fin Ψ.d → F) × (Fin Ψ.d → F)) : ℝ) := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [prodCheckHeavy_card_eq, hN]
  rw [div_le_div_iff₀ (by positivity) hEqpos]
  push_cast
  have harithnn : (0 : ℝ) ≤ ((prodCheckArithSet Ψ hwin a').card : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hprodle'
      (mul_nonneg harithnn (le_of_lt hEqpos)), hEqpos, hPtpos]

/-- **§3.7, steps A–C: `arithFrac > |F|^{-5/8}`.** From the
heavyFrac-threshold (`|F|^{-5/8}·(1−1/|F|) + 1/|F| < satFrac`), `heavyFrac >
|F|^{-5/8}`, and the separability bound `arithFrac ≥ heavyFrac`, the
recovered input assignment's satisfied set `arithSet` has fraction `>
|F|^{-5/8}`. -/
theorem prodCheckArithFrac_gt58 (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment)
    (hgt : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) * (1 - 1 / (Fintype.card F : ℝ))
        + 1 / (Fintype.card F : ℝ) < a'.satFrac)
    (hF : 1 < (Fintype.card F : ℝ)) :
    (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) <
      ((prodCheckArithSet Ψ hwin a').card : ℝ) / (Fintype.card Ψ.EqIn : ℝ) := by
  have h1 := prodCheckSystem_heavyFrac_gt58_of_satFrac_gt Ψ hwin a' hgt hF
  have h2 := prodCheckArithFrac_ge_heavyFrac Ψ hwin a'
  exact lt_of_lt_of_le h1 h2

/-- The recovered input assignment `A(v) := g(xPt v, xI)` (with `g := a'.active
()`), as an `Assignment` of `prodCheckInputSystem Ψ`. -/
def prodCheckRecovered (Ψ : ProductCheckInput F n)
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment) :
    (prodCheckInputSystem Ψ).Assignment where
  active := fun i => Empty.elim i
  core := fun v => (a'.active ()).eval (pairPoint (Ψ.xPt v) Ψ.xI)

/-- **§3.7, steps D–E: the recovered `A` satisfies `arithSet`.** Under the
`prodCheck_restriction` degree/field hypotheses, for every `ψ` with `arithEval ψ
g = 0` the recovered `A` makes `rawEval ψ A = 0`. Hence `arithSet` is a subset of
the satisfied-equation set of `prodCheckInputSystem Ψ` under `A`. -/
theorem prodCheckArithSet_subset_recovered_sat (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hR : ((((prodCheckDomain F Ψ.d hwin).upperDeg * 1) * 1 +
        ((prodCheckDomain F Ψ.d hwin).upperDeg * 1) * 1 : ℕ) : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4))
    (hsat : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
      Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
        ((a'.active ()).ofLE (Nat.le_refl _)).eval x =
          (((a'.active ()).restrictSecondHalf Ψ.xI).doubleProduct).eval x)) :
    prodCheckArithSet Ψ hwin a' ⊆
      (Finset.univ : Finset (prodCheckInputSystem Ψ).EqIdx).filter
        (fun e => (prodCheckInputSystem Ψ).evalEq e
          (prodCheckRecovered Ψ hwin a').active
          (prodCheckRecovered Ψ hwin a').core = 0) := by
  classical
  set g := a'.active () with hg
  intro e he
  rw [prodCheckArithSet, Finset.mem_filter] at he
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  -- evalEq reduces to rawEval at the recovered core.
  show Ψ.rawEval e (prodCheckRecovered Ψ hwin a').core = 0
  have harith : Ψ.arithEval e g = 0 := he.2
  have := prodCheck_restriction Ψ g hcard hR hsat e harith
  show Ψ.rawEval e (fun v => (a'.active ()).eval (pairPoint (Ψ.xPt v) Ψ.xI)) = 0
  exact this

/-- **The §3.7 Ω-accounting.** From the heavyFrac-threshold and the
`prodCheck_restriction` hypotheses, the recovered input assignment
`A := prodCheckRecovered` satisfies an `> |F|^{-5/8}` fraction of `Ψ`'s input
equations: `(prodCheckRecovered …).satFrac > |F|^{-5/8}`. -/
theorem prodCheck_recovered_satFrac_gt58 (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment)
    (hcard : 2 < (Fintype.card F : ℝ) ^ ((1 : ℝ) / 8))
    (hR : ((((prodCheckDomain F Ψ.d hwin).upperDeg * 1) * 1 +
        ((prodCheckDomain F Ψ.d hwin).upperDeg * 1) * 1 : ℕ) : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 4))
    (hsat : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) ≤
      Probability.eventProb (fun x : Fin (Ψ.d + Ψ.d) → F =>
        ((a'.active ()).ofLE (Nat.le_refl _)).eval x =
          (((a'.active ()).restrictSecondHalf Ψ.xI).doubleProduct).eval x))
    (hgt : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) * (1 - 1 / (Fintype.card F : ℝ))
        + 1 / (Fintype.card F : ℝ) < a'.satFrac)
    (hF : 1 < (Fintype.card F : ℝ)) :
    (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) < (prodCheckRecovered Ψ hwin a').satFrac := by
  classical
  have hEqpos : (0 : ℝ) < (Fintype.card Ψ.EqIn : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardne : Fintype.card (prodCheckInputSystem Ψ).EqIdx ≠ 0 :=
    @Fintype.card_ne_zero Ψ.EqIn _ _
  -- arithFrac > |F|^{-5/8}
  have harith := prodCheckArithFrac_gt58 Ψ hwin a' hgt hF
  -- arithSet ⊆ satisfied set of A
  have hsub := prodCheckArithSet_subset_recovered_sat Ψ hwin a' hcard hR hsat
  -- satFrac of A ≥ arithFrac (card monotonicity / division)
  have hcardle : (prodCheckArithSet Ψ hwin a').card ≤
      ((Finset.univ : Finset (prodCheckInputSystem Ψ).EqIdx).filter
        (fun e => (prodCheckInputSystem Ψ).evalEq e
          (prodCheckRecovered Ψ hwin a').active
          (prodCheckRecovered Ψ hwin a').core = 0)).card :=
    Finset.card_le_card hsub
  have hsatfrac : (prodCheckRecovered Ψ hwin a').satFrac =
      (((Finset.univ : Finset (prodCheckInputSystem Ψ).EqIdx).filter
        (fun e => (prodCheckInputSystem Ψ).evalEq e
          (prodCheckRecovered Ψ hwin a').active
          (prodCheckRecovered Ψ hwin a').core = 0)).card : ℝ) /
        (Fintype.card (prodCheckInputSystem Ψ).EqIdx : ℝ) := by
    unfold RestrictedEqSystem.Assignment.satFrac
    rw [dite_eq_right hcardne]
  rw [hsatfrac]
  have hEqIdx : (Fintype.card (prodCheckInputSystem Ψ).EqIdx : ℝ) = (Fintype.card Ψ.EqIn : ℝ) := rfl
  rw [hEqIdx]
  -- arithFrac ≤ satFrac
  have hmono : ((prodCheckArithSet Ψ hwin a').card : ℝ) / (Fintype.card Ψ.EqIn : ℝ) ≤
      (((Finset.univ : Finset (prodCheckInputSystem Ψ).EqIdx).filter
        (fun e => (prodCheckInputSystem Ψ).evalEq e
          (prodCheckRecovered Ψ hwin a').active
          (prodCheckRecovered Ψ hwin a').core = 0)).card : ℝ) /
        (Fintype.card Ψ.EqIn : ℝ) := by
    have hcardle' : ((prodCheckArithSet Ψ hwin a').card : ℝ) ≤
        (((Finset.univ : Finset (prodCheckInputSystem Ψ).EqIdx).filter
          (fun e => (prodCheckInputSystem Ψ).evalEq e
            (prodCheckRecovered Ψ hwin a').active
            (prodCheckRecovered Ψ hwin a').core = 0)).card : ℝ) := by
      exact_mod_cast hcardle
    gcongr
  exact lt_of_lt_of_le harith hmono

/-- **`prodCheckSystem` `satFrac` is eval-invariant in the active LDF.** Two
assignments whose active LDFs evaluate equally everywhere (and share the core)
have equal `satFrac`, since `evalEq` reads the active LDF only through `arithEval`
and the product-test residual, both eval-only. -/
theorem prodCheckSystem_satFrac_eval_congr (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a b : (prodCheckSystem Ψ hwin).Assignment)
    (heval : ∀ x, (a.active ()).eval x = (b.active ()).eval x) :
    a.satFrac = b.satFrac := by
  classical
  have heval' : ∀ x : Fin (Ψ.d + Ψ.d) → F,
      (a.active ()).eval x = (b.active ()).eval x := fun x => heval x
  have hevalEq : ∀ e : (prodCheckSystem Ψ hwin).EqIdx,
      (prodCheckSystem Ψ hwin).evalEq e a.active a.core =
        (prodCheckSystem Ψ hwin).evalEq e b.active b.core := by
    intro e
    show e.2.2.1 * Ψ.arithEval e.1 (a.active ()) +
        e.2.2.2 * ((a.active ()).eval (pairPoint e.2.1.1 Ψ.xI) *
          (a.active ()).eval (pairPoint e.2.1.2 Ψ.xI) -
          (a.active ()).eval (pairPoint e.2.1.1 e.2.1.2)) =
      e.2.2.1 * Ψ.arithEval e.1 (b.active ()) +
        e.2.2.2 * ((b.active ()).eval (pairPoint e.2.1.1 Ψ.xI) *
          (b.active ()).eval (pairPoint e.2.1.2 Ψ.xI) -
          (b.active ()).eval (pairPoint e.2.1.1 e.2.1.2))
    have harith : Ψ.arithEval e.1 (a.active ()) = Ψ.arithEval e.1 (b.active ()) := by
      unfold ProductCheckInput.arithEval
      congr 1
      · congr 1
        exact Finset.sum_congr rfl
          (fun v _ => congrArg (fun t => Ψ.lin e.1 v * t) (heval' _))
      · exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl
          (fun v _ => congrArg (fun t => Ψ.quad e.1 u v * t) (heval' _)))
    rw [harith, heval' (pairPoint e.2.1.1 Ψ.xI), heval' (pairPoint e.2.1.2 Ψ.xI),
      heval' (pairPoint e.2.1.1 e.2.1.2)]
  have hfilter :
      ((Finset.univ : Finset (prodCheckSystem Ψ hwin).EqIdx).filter
        (fun e => (prodCheckSystem Ψ hwin).evalEq e a.active a.core = 0)) =
      ((Finset.univ : Finset (prodCheckSystem Ψ hwin).EqIdx).filter
        (fun e => (prodCheckSystem Ψ hwin).evalEq e b.active b.core = 0)) := by
    apply Finset.filter_congr
    intro e _
    rw [hevalEq e]
  unfold RestrictedEqSystem.Assignment.satFrac
  rw [hfilter]

/-! ### The existential form of the soundness conclusion

The paper's soundness statement ("for at least one of the equations ψ") is the
existential `∃ e, arithEval e g = 0`, not the universal `∀ e, arithEval e g = 0`.
We derive it from `heavyFrac > |F|^{-5/8} > 0`: the heavy set is nonempty, and
projecting its first coordinate yields a `ψ` with `arithEval ψ g = 0`. (The
stronger Ω-fraction form is `prodCheckArithFrac_gt58` /
`prodCheck_recovered_satFrac_gt58` above.) -/

/-- **The heavy set is nonempty from `heavyFrac > |F|^{-5/8}`.** A strictly
positive fraction forces `card > 0`. -/
theorem prodCheckHeavy_nonempty_of_gt58 (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment)
    (hgt : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) * (1 - 1 / (Fintype.card F : ℝ))
        + 1 / (Fintype.card F : ℝ) < a'.satFrac)
    (hF : 1 < (Fintype.card F : ℝ)) :
    (prodCheckHeavy Ψ hwin a').Nonempty := by
  classical
  have : Nonempty (Fin Ψ.d → F) := ⟨fun _ => 0⟩
  have h1 := prodCheckSystem_heavyFrac_gt58_of_satFrac_gt Ψ hwin a' hgt hF
  -- |F|^{-5/8} > 0, and |F|^{-5/8} < heavyFrac, so heavyFrac > 0, so card > 0.
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) := by
    apply Real.rpow_pos_of_pos; linarith
  have hNpos : (0 : ℝ) < (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcardpos : (0 : ℝ) < ((prodCheckHeavy Ψ hwin a').card : ℝ) := by
    have hfracpos : (0 : ℝ) < ((prodCheckHeavy Ψ hwin a').card : ℝ) /
        (Fintype.card (Ψ.EqIn × ((Fin Ψ.d → F) × (Fin Ψ.d → F))) : ℝ) := lt_trans hpos h1
    by_contra hle
    rw [not_lt] at hle
    have : ((prodCheckHeavy Ψ hwin a').card : ℝ) = 0 := le_antisymm hle (by positivity)
    rw [this, zero_div] at hfracpos
    exact lt_irrefl 0 hfracpos
  rw [← Finset.card_pos]
  exact_mod_cast hcardpos

/-- **Existential soundness conclusion.** From the heavyFrac-threshold, there
exists an input equation `e` whose arithmetized copy under `g := a'.active ()`
vanishes. This is the paper's "for at least one of the equations ψ", derived from
`heavyFrac > 0`. -/
theorem prodCheck_exists_arithEval_eq_zero (Ψ : ProductCheckInput F n)
    [Fintype Ψ.EqIn] [Nonempty Ψ.EqIn]
    (hwin : ⌈(Fintype.card F : ℝ) ^ ((1 : ℝ) / 8)⌉₊ ≤
      ⌊(Fintype.card F : ℝ) ^ ((1 : ℝ) / 4)⌋₊)
    (a' : (prodCheckSystem Ψ hwin).Assignment)
    (hgt : (Fintype.card F : ℝ) ^ (-(5 : ℝ) / 8) * (1 - 1 / (Fintype.card F : ℝ))
        + 1 / (Fintype.card F : ℝ) < a'.satFrac)
    (hF : 1 < (Fintype.card F : ℝ)) :
    ∃ e : Ψ.EqIn, Ψ.arithEval e (a'.active ()) = 0 := by
  classical
  obtain ⟨t, ht⟩ := prodCheckHeavy_nonempty_of_gt58 Ψ hwin a' hgt hF
  rw [prodCheckHeavy, Finset.mem_filter] at ht
  exact ⟨t.1, ht.2.1⟩

end SystemLevel

/-! ### The empty system

The restricted equation system with no domains, variables or equations. It is not the output
of any reduction of the paper. -/

variable [CommSemiring F] [DecidableEq F]

/-- The trivial restricted equation system: empty active domains, empty
core variables, empty equation set. -/
def trivialRestrictedEqSystem (F : Type*) [CommSemiring F] [DecidableEq F] :
    RestrictedEqSystem F where
  ActIdx := Empty
  activeDomain := fun e => Empty.elim e
  CoreIdx := Empty
  EqIdx := Empty
  evalEq := fun e _ _ => Empty.elim e
  activeDep := fun e => Empty.elim e
  coreDep := fun e => Empty.elim e

instance trivialRestrictedEqSystem.instFintypeEqIdx
    (F : Type*) [CommSemiring F] [DecidableEq F] :
    Fintype (trivialRestrictedEqSystem F).EqIdx :=
  inferInstanceAs (Fintype Empty)

instance trivialRestrictedEqSystem.instFintypeActIdx
    (F : Type*) [CommSemiring F] [DecidableEq F] :
    Fintype (trivialRestrictedEqSystem F).ActIdx :=
  inferInstanceAs (Fintype Empty)

instance trivialRestrictedEqSystem.instFintypeCoreIdx
    (F : Type*) [CommSemiring F] [DecidableEq F] :
    Fintype (trivialRestrictedEqSystem F).CoreIdx :=
  inferInstanceAs (Fintype Empty)

end

end
end PCP.DFKRS
