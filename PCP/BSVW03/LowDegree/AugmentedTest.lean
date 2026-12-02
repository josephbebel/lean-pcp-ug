import PCP.BSVW03.LowDegree.Theorem41
import PCP.Polynomial.SchwartzZippel
import PCP.Composition.Soundness
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# BSVW §4 — the *augmented* derandomized low-degree test

Theorem 4.1 of Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW), formalized in
`PCP.BSVW03.LowDegree.Theorem41`, only concludes closeness to total degree `m·d`. §4.1 says how
to repair this and defers the proof to the full version:

> We note that the above Theorem only concludes that `f` is close to a polynomial of total degree
> at most `md`.  However, the following augmentation to the above test can be used to verify that
> `f` is actually close to degree `d`: With probability `1/2`, instead of executing the above test,
> we choose `x` at random in `𝔽^m` and accept if `f` agrees with the line polynomial
> `g(ℓ_{0,x})` at `x`.  (Note that here the direction is completely uniform, instead of being
> restricted to `S`.)
>
> In the full version of the paper, we show that if `(f, g)` pass the augmented test with high
> probability, then `f` is actually close to a polynomial of total degree `d`.  The parameters are
> identical to those in Theorem 4.1, except that we also require `md ≤ α|𝔽|`.

The full version never appeared.  The argument formalized here is the one written out by

> Guruswami, Lin, Ren, Sun, Wu (GLRSW), *Almost Optimal Time Lower Bound for Approximating
> Parameterized Clique, CSP, and More, under ETH*, ECCC TR24-075:

**Definition A.5** (App. A.1) is the augmented test, **Theorem A.6** (App. A.2) is the statement,
and its proof is in App. A.2.

GLRSW work in the "parallel" (vector-valued `f : 𝔽^m → 𝔽^t`) setting; as throughout this
component we formalize the **`t = 1` (scalar) specialization**, reading "parallel degree-`d`" as
"total degree `≤ d`".

## Definition A.5, at `t = 1`

> Let `S ⊆ 𝔽^m` and `f : 𝔽^m → 𝔽`, `g : 𝕃 → 𝔽^{(d)}`.  The augmented derandomized low degree test
> `AugLDTest_S^{f,g}` is executed as follows: with equal probability we perform one of the
> following two tests:
> * Independently select `x ∼ 𝔽^m` and `y ∼ S`, then accept iff `f(x) = g(ℓ_{x,y})(x)`.
> * Select `z ∼ 𝔽^m`, then accept iff `f(z) = g(ℓ_{0^m,z})(z)`.

The first test is `ldTestRejectionProb`.  The second test ranges over *all* directions
`z ∈ 𝔽^m`, not just the ones the biased set `S` supplies, so its lines are not lines of the
`LineSystem direction` used by the first test.  We therefore model the oracle's
answers on origin lines directly, by the univariate polynomial the prover attaches to `ℓ_{0,z}`
*read in the parametrization `t ↦ t · z`*:

* `originPoly z` is that polynomial, so the value the prover claims at the point `t · z` is
  `(originPoly z).eval t`, and the test's point `z = 1 · z` reads `(originPoly z).eval 1`;
* `IsOriginRescaling` records the one structural fact that makes `g` a function of the *line*
  rather than of the *direction vector*: `ℓ_{0,z}` and `ℓ_{0,c·z}` are the same line, and the
  point called `t` in the second naming is the point called `c·t` in the first.

Together these say that the prover supplies one degree-`≤ d` polynomial per line through the
origin.

## Main results

* `eval_smul_of_isHomogeneous`, `dilationPoly` — `f'(i·w)` as a univariate polynomial in `i`
  whose `i^k` coefficient is the degree-`k` homogeneous component of `f'` evaluated at `w`.
* `augRejectionProb`, `originRejectionProb`, `ldTestRejectionProb_le_two_mul_aug` — **(a)**,
  Definition A.5 and the bound on each of its two tests.
* `eventProb_dilationAgree_le` — **(b)**, the Schwartz–Zippel step of
  App. A.2.
* `eventProb_dilationAgree_ge`, `totalDegree_le_of_originAgree` — **(c)**, inequality (8) and the
  degree collapse of App. A.2.
* `exists_augmentedLowDegreeAnalysis` — **(d)**, Theorem A.6.

## How the statement below differs from GLRSW's printed Theorem A.6

Besides the hypotheses of `exists_lowDegreeAnalysis'` (discussed in
`PCP.BSVW03.LowDegree.Theorem41`: `5·d ≤ |𝔽|`, the explicit `2¹⁰⁰` parameter shapes,
`IsCanonicalLineSystem L`, `∀ w, direction w ≠ 0`, `(|Y| : ℝ) ≤ |𝔽|^m`, `1 ≤ m`), the augmented
theorem assumes:

* `6 * (m * d) ≤ |𝔽|` — GLRSW's own extra hypothesis (App. A.2), BSVW's
  `md ≤ α|𝔽|` (§4.1);
* `IsOriginRescaling originPoly` and `∀ z, (originPoly z).natDegree ≤ d` — the origin-lines half
  of the paper's single oracle `g : 𝕃 → 𝔽^{(d)}`, as explained above;
* `Nonempty Y` — the biased set is nonempty, so that the first test has a sample space.

The `z = 0` degenerate "line" `ℓ_{0,0}` is *not* assumed away: `IsOriginRescaling` constrains the
oracle only at `z ≠ 0`, and the resulting loss of `1/|𝔽|^m ≤ 1/|𝔽|` is bounded by
`eventProb_eq_zero_le` and absorbed by the `|𝔽| ≥ 6md` threshold
(`two_mul_div_add_inv_le_half`).
-/

namespace PCP.BSVW03
section

open DHK
open scoped BigOperators
open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ### Homogeneous components and the dilation polynomial

App. A.2: "conditioned on `w`, `f'(i·w)` is a univariate degree-`md`
polynomial in `i`", and "the coefficient of `i^{d'}` in `f'(i·w)` is a non-zero degree-`d'`
polynomial [in `w`]".  Both statements are the observation that the `i^k` coefficient of
`i ↦ P(i·w)` is the degree-`k` homogeneous component of `P`, evaluated at `w`. -/

omit [Fintype F] in
/-- A homogeneous polynomial of degree `n` scales as `c^n` under dilation of its argument. -/
theorem eval_smul_of_isHomogeneous {σ : Type*} {n : ℕ} {φ : MvPolynomial σ F}
    (hφ : φ.IsHomogeneous n) (c : F) (x : σ → F) :
    MvPolynomial.eval (c • x) φ = c ^ n * MvPolynomial.eval x φ := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : n = ∑ i ∈ d.support, d i := hφ.degree_eq_sum_deg_support hd
  have hprod : ∏ i ∈ d.support, (c • x) i ^ d i
      = c ^ n * ∏ i ∈ d.support, x i ^ d i := by
    have : ∀ i ∈ d.support, (c • x) i ^ d i = c ^ d i * x i ^ d i := by
      intro i _
      simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← hdeg]
  rw [hprod]
  ring

variable {m : ℕ}

omit [Fintype F] in
/-- The dilation polynomial `i ↦ P(i · w)`, written out in the homogeneous decomposition of `P`
(App. A.2). -/
def dilationPoly (P : MvPolynomial (Fin m) F) (w : Fin m → F) : Polynomial F :=
  ∑ k ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval w (MvPolynomial.homogeneousComponent k P)) * Polynomial.X ^ k

omit [Fintype F] in
/-- `dilationPoly P w` really is `i ↦ P(i · w)`. -/
theorem eval_dilationPoly (P : MvPolynomial (Fin m) F) (w : Fin m → F) (c : F) :
    (dilationPoly P w).eval c = MvPolynomial.eval (c • w) P := by
  classical
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  rw [map_sum]
  simp only [dilationPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous k P)]
  ring

omit [Fintype F] in
/-- The dilation polynomial has degree at most the total degree of `P`. -/
theorem natDegree_dilationPoly_le (P : MvPolynomial (Fin m) F) (w : Fin m → F) :
    (dilationPoly P w).natDegree ≤ P.totalDegree := by
  classical
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

omit [Fintype F] in
/-- The top coefficient of the dilation polynomial is the top homogeneous component of `P`,
evaluated at the direction (App. A.2). -/
theorem coeff_dilationPoly_totalDegree (P : MvPolynomial (Fin m) F) (w : Fin m → F) :
    (dilationPoly P w).coeff P.totalDegree =
      MvPolynomial.eval w (MvPolynomial.homogeneousComponent P.totalDegree P) := by
  classical
  simp [dilationPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

omit [Fintype F] in
/-- The top homogeneous component of a nonzero polynomial is nonzero.  This is GLRSW's "the
coefficient of `i^{d'}` … is a **non-zero** degree-`d'` polynomial"
(App. A.2). -/
theorem homogeneousComponent_totalDegree_ne_zero {P : MvPolynomial (Fin m) F} (hP : P ≠ 0) :
    MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  have hsupp : P.support.Nonempty := by
    rwa [MvPolynomial.support_nonempty]
  obtain ⟨d, hd, hdeg⟩ :=
    Finset.exists_mem_eq_sup P.support hsupp (fun s : Fin m →₀ ℕ => s.sum fun _ e => e)
  have hsum : Finsupp.degree d = d.sum fun _ e => e := rfl
  have hdeg' : Finsupp.degree d = P.totalDegree := by
    rw [hsum, MvPolynomial.totalDegree, hdeg]
  intro hzero
  have : ((MvPolynomial.homogeneousComponent P.totalDegree P)).coeff (d)
      = (P).coeff (d) := by
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg']
  rw [hzero] at this
  exact (MvPolynomial.mem_support_iff.mp hd) this.symm

/-! ### (a) The augmented test (Definition A.5, App. A.1) -/

variable {Y : Type*} [Fintype Y] {direction : Y → (Fin m → F)}

/-- The rescaling law an origin-lines oracle satisfies because it is a function of the *line*
`ℓ_{0,z}` and not of the direction vector `z`: `ℓ_{0,c·z} = ℓ_{0,z}`, and the point named `t` in
the `c·z` parametrization is the point named `c·t` in the `z` parametrization. -/
def IsOriginRescaling (originPoly : (Fin m → F) → Polynomial F) : Prop :=
  ∀ c : F, c ≠ 0 → ∀ z : Fin m → F, z ≠ 0 → ∀ t : F,
    (originPoly (c • z)).eval t = (originPoly z).eval (c * t)

variable [DecidableEq F]

/-- **The second test of `AugLDTest`** (App. A.1): pick `z ∼ 𝔽^m` and
reject iff `f(z) ≠ g(ℓ_{0,z})(z)`.  Unlike the first test, the direction is uniform over all
of `𝔽^m`. -/
def originRejectionProb (originPoly : (Fin m → F) → Polynomial F) (f : (Fin m → F) → F) : ℝ :=
  eventProb (fun z : Fin m → F => (originPoly z).eval 1 ≠ f z)

/-- **The augmented derandomized low-degree test** (App. A.1,
§4.1): with equal probability run `LDTest_S^{f,g}` or the origin-line check. -/
def augRejectionProb (L : LineSystem direction) (f : (Fin m → F) → F)
    (g : L.Line → Polynomial F) (originPoly : (Fin m → F) → Polynomial F) : ℝ :=
  (ldTestRejectionProb L f g + originRejectionProb originPoly f) / 2

omit [DecidableEq F] in
theorem originRejectionProb_nonneg (originPoly : (Fin m → F) → Polynomial F)
    (f : (Fin m → F) → F) : 0 ≤ originRejectionProb originPoly f :=
  eventProb_nonneg _

/-- `LDTest_S` is run with probability `1/2`, so it rejects at most twice as often as the
augmented test (App. A.2). -/
theorem ldTestRejectionProb_le_two_mul_aug (L : LineSystem direction) (f : (Fin m → F) → F)
    (g : L.Line → Polynomial F) (originPoly : (Fin m → F) → Polynomial F) :
    ldTestRejectionProb L f g ≤ 2 * augRejectionProb L f g originPoly := by
  have := originRejectionProb_nonneg originPoly f
  rw [augRejectionProb]
  linarith

/-- Likewise for the origin-line test. -/
theorem originRejectionProb_le_two_mul_aug (L : LineSystem direction) (f : (Fin m → F) → F)
    (g : L.Line → Polynomial F) (originPoly : (Fin m → F) → Polynomial F) :
    originRejectionProb originPoly f ≤ 2 * augRejectionProb L f g originPoly := by
  have := ldTestRejectionProb_nonneg L f g
  rw [augRejectionProb]
  linarith

/-! ### (b) The Schwartz–Zippel step (App. A.2)

> conditioned on `w`, `f'(i·w)` is a univariate degree-`md` polynomial in `i`.  Let
> `d < d' ≤ md` be the degree of `f'`.  Then the coefficient of `i^{d'}` in `f'(i·w)` is a
> non-zero degree-`d'` polynomial.  By Schwartz–Zippel it vanishes on at most `d'/|𝔽|` fraction of
> choices of `w`.  For each `w` that the top coefficient does not vanish, `f'(i·w)` agrees with
> `g(ℓ_{0,w})(i·w)` on at most `d'` choices of `i` since `g(ℓ_{0,w})` is degree-`d` and `d < d'`. -/

/-- The fibrewise half of (b): for a direction `w` at which the top homogeneous component of `P`
does not vanish, the dilation `i ↦ P(i·w)` agrees with any degree-`≤ d < P.totalDegree`
univariate polynomial on at most a `P.totalDegree / |𝔽|` fraction of parameters `i`. -/
theorem eventProb_fiber_dilationAgree_le (P : MvPolynomial (Fin m) F) (q : Polynomial F)
    {d : ℕ} (hq : q.natDegree ≤ d) (hlt : d < P.totalDegree) (w : Fin m → F)
    (hw : MvPolynomial.eval w (MvPolynomial.homogeneousComponent P.totalDegree P) ≠ 0) :
    eventProb (fun i : F => MvPolynomial.eval (i • w) P = q.eval i) ≤
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
  classical
  set Q : Polynomial F := dilationPoly P w - q with hQdef
  have hqlt : q.natDegree < P.totalDegree := lt_of_le_of_lt hq hlt
  have hQcoeff : Q.coeff P.totalDegree =
      MvPolynomial.eval w (MvPolynomial.homogeneousComponent P.totalDegree P) := by
    rw [hQdef, Polynomial.coeff_sub, coeff_dilationPoly_totalDegree,
      Polynomial.coeff_eq_zero_of_natDegree_lt hqlt, sub_zero]
  have hQ : Q ≠ 0 := by
    intro h
    apply hw
    rw [← hQcoeff, h, Polynomial.coeff_zero]
  have hQdeg : Q.natDegree ≤ P.totalDegree :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (natDegree_dilationPoly_le P w) (le_of_lt hqlt))
  calc eventProb (fun i : F => MvPolynomial.eval (i • w) P = q.eval i)
      ≤ eventProb (fun i : F => Q.eval i = 0) := by
        refine eventProb_mono fun i hi => ?_
        rw [hQdef, Polynomial.eval_sub, eval_dilationPoly, hi, sub_self]
    _ ≤ (Q.natDegree : ℝ) / (Fintype.card F : ℝ) :=
        polynomial_zero_eventProb_le_natDegree_div_card Q hQ
    _ ≤ (P.totalDegree : ℝ) / (Fintype.card F : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hQdeg) (Nat.cast_nonneg _)

/-- The top homogeneous component vanishes on at most a `P.totalDegree / |𝔽|` fraction of
directions (App. A.2). -/
theorem eventProb_topComponent_zero_le {P : MvPolynomial (Fin m) F} (hP : P ≠ 0) :
    eventProb (fun w : Fin m → F =>
        MvPolynomial.eval w (MvPolynomial.homogeneousComponent P.totalDegree P) = 0) ≤
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
  have hH := homogeneousComponent_totalDegree_ne_zero hP
  refine le_trans (PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card _ hH) ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P).totalDegree_le

/-- **(b)**, the combined bound `2d'/|𝔽|` of App. A.2: a polynomial of total
degree `d' > d` agrees with *any* origin-line oracle of degree `≤ d` on at most a `2d'/|𝔽|`
fraction of pairs `(i, w)`. -/
theorem eventProb_dilationAgree_le (P : MvPolynomial (Fin m) F)
    (originPoly : (Fin m → F) → Polynomial F) {d : ℕ}
    (hdeg : ∀ z, (originPoly z).natDegree ≤ d) (hlt : d < P.totalDegree) :
    eventProb (fun s : F × (Fin m → F) =>
        MvPolynomial.eval (s.1 • s.2) P = (originPoly s.2).eval s.1) ≤
      2 * (P.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hP : P ≠ 0 := by
    intro h
    rw [h, MvPolynomial.totalDegree_zero] at hlt
    exact Nat.not_lt_zero d hlt
  set V : (Fin m → F) → Prop := fun w =>
    MvPolynomial.eval w (MvPolynomial.homogeneousComponent P.totalDegree P) = 0 with hVdef
  set E : F × (Fin m → F) → Prop := fun s =>
    MvPolynomial.eval (s.1 • s.2) P = (originPoly s.2).eval s.1 with hEdef
  have hgood : eventProb (fun s : F × (Fin m → F) => E s ∧ ¬ V s.2) ≤
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
    refine eventProb_prod_le_of_left_fiber_bound _ fun w => ?_
    by_cases hw : V w
    · have : eventProb (fun i : F => E (i, w) ∧ ¬ V w) = 0 := by
        rw [show (fun i : F => E (i, w) ∧ ¬ V w) = (fun _ : F => False) by
          funext i; simp [hw]]
        exact eventProb_false
      rw [this]
      positivity
    · refine le_trans (eventProb_mono fun i hi => hi.1) ?_
      exact eventProb_fiber_dilationAgree_le P (originPoly w) (hdeg w) hlt w hw
  have hbad : eventProb (fun s : F × (Fin m → F) => V s.2) ≤
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
    have hEq : eventProb (fun s : F × (Fin m → F) => V s.2) = eventProb V := by
      have hfub := eventProb_prod_eq_avg_right (fun (_ : F) (b : Fin m → F) => V b)
      rw [hfub]
      simp only [eventProb_const]
      rfl
    rw [hEq]
    exact eventProb_topComponent_zero_le hP
  have hsplit : eventProb E ≤
      eventProb (fun s : F × (Fin m → F) => E s ∧ ¬ V s.2) +
        eventProb (fun s : F × (Fin m → F) => V s.2) := by
    refine le_trans (eventProb_mono (E := E)
      (F := fun s : F × (Fin m → F) => (E s ∧ ¬ V s.2) ∨ V s.2) fun s hs => ?_) ?_
    · by_cases hv : V s.2
      · exact Or.inr hv
      · exact Or.inl ⟨hs, hv⟩
    · exact eventProb_or_le _ _
  have hfin := hsplit.trans (add_le_add hgood hbad)
  have hring : 2 * (P.totalDegree : ℝ) / (Fintype.card F : ℝ) =
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) +
        (P.totalDegree : ℝ) / (Fintype.card F : ℝ) := by ring
  rw [hring]
  exact hfin

/-! ### (c) The degree collapse (App. A.2)

> conditioned on `i ≠ 0`, we have `ℓ_{0,w} = ℓ_{0,i·w}` and `i·w` being uniform in `𝔽^m`. -/

/-- Averaging bound: a nonnegative function that is at least `c` away from a single point has
average at least `(1 - 1/|α|)·c`.  This is the "conditioned on `i ≠ 0`" step. -/
theorem one_sub_inv_mul_le_avg {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (a₀ : α) (g : α → ℝ) (c : ℝ) (hnn : ∀ x, 0 ≤ g x) (h : ∀ x, x ≠ a₀ → c ≤ g x) :
    (1 - 1 / (Fintype.card α : ℝ)) * c ≤ Probability.avg g := by
  classical
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hpos
  have hsub : ((Finset.univ.erase a₀).card : ℝ) = (Fintype.card α : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ,
      Nat.cast_sub hpos, Nat.cast_one]
  have h1 : ∑ _x ∈ Finset.univ.erase a₀, c ≤ ∑ x ∈ Finset.univ.erase a₀, g x :=
    Finset.sum_le_sum fun x hx => h x (Finset.ne_of_mem_erase hx)
  rw [Finset.sum_const, nsmul_eq_mul, hsub] at h1
  have h2 : ∑ x ∈ Finset.univ.erase a₀, g x ≤ ∑ x : α, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun x _ _ => hnn x
  have h3 : ((Fintype.card α : ℝ) - 1) * c ≤ ∑ x : α, g x := le_trans h1 h2
  rw [Probability.avg, le_div_iff₀ hcard]
  have hrw : (1 - 1 / (Fintype.card α : ℝ)) * c * (Fintype.card α : ℝ)
      = ((Fintype.card α : ℝ) - 1) * c := by
    field_simp
  rw [hrw]
  exact h3

omit [DecidableEq F] in
/-- The `z = 0` exception costs at most `1/|𝔽|`. -/
theorem eventProb_eq_zero_le (hm : 1 ≤ m) :
    eventProb (fun z : Fin m → F => z = 0) ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hFcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hFR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hFcard
  have hev : eventProb (fun z : Fin m → F => z = 0)
      = ((({0} : Finset (Fin m → F))).card : ℝ) / (Fintype.card (Fin m → F) : ℝ) := by
    rw [← eventProb_mem_finset]
    exact eventProb_equiv (Equiv.refl _) _ _ fun z => by simp
  have hcard : (Fintype.card (Fin m → F) : ℝ) = (Fintype.card F : ℝ) ^ m := by
    simp
  rw [hev, Finset.card_singleton, Nat.cast_one, hcard]
  refine one_div_le_one_div_of_le (by linarith) ?_
  calc (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (Fintype.card F : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm

/-- The `i ≠ 0` fibre of App. A.2: rescaling `w ↦ i·w` is a bijection of
`𝔽^m` that carries the origin-line agreement event at parameter `i` to the agreement event at
parameter `1`, except at the degenerate direction `w = 0`. -/
theorem eventProb_fiber_dilationAgree_ge (P : MvPolynomial (Fin m) F)
    (originPoly : (Fin m → F) → Polynomial F) (hres : IsOriginRescaling originPoly)
    (hm : 1 ≤ m) {i : F} (hi : i ≠ 0) :
    eventProb (fun z : Fin m → F => MvPolynomial.eval z P = (originPoly z).eval 1)
        - 1 / (Fintype.card F : ℝ) ≤
      eventProb (fun w : Fin m → F =>
        MvPolynomial.eval (i • w) P = (originPoly w).eval i) := by
  classical
  set e : (Fin m → F) ≃ (Fin m → F) :=
    { toFun := fun w => i • w
      invFun := fun z => i⁻¹ • z
      left_inv := fun w => by simp [inv_smul_smul₀ hi]
      right_inv := fun z => by simp [smul_inv_smul₀ hi] } with hedef
  have htransfer : eventProb (fun w : Fin m → F =>
      (MvPolynomial.eval (i • w) P = (originPoly w).eval i) ∧ w ≠ 0) =
        eventProb (fun z : Fin m → F =>
          (MvPolynomial.eval z P = (originPoly z).eval 1) ∧ z ≠ 0) := by
    refine eventProb_equiv e _ _ fun w => ?_
    have hew : e w = i • w := rfl
    by_cases hw : w = 0
    · have hz : e w = 0 := by rw [hew, hw, smul_zero]
      rw [hz, hw]
      simp
    · have hiw : i • w ≠ 0 := by
        intro h
        exact hw (by simpa [inv_smul_smul₀ hi] using congrArg (fun z => i⁻¹ • z) h)
      have hkey : (originPoly w).eval i = (originPoly (i • w)).eval 1 := by
        have hr := hres i hi w hw 1
        rw [mul_one] at hr
        exact hr.symm
      rw [hew, hkey]
      simp [hw, hiw]
  have hdrop : eventProb (fun z : Fin m → F => MvPolynomial.eval z P = (originPoly z).eval 1)
      ≤ eventProb (fun z : Fin m → F =>
          (MvPolynomial.eval z P = (originPoly z).eval 1) ∧ z ≠ 0)
        + eventProb (fun z : Fin m → F => z = 0) := by
    refine le_trans (eventProb_mono (F := fun z : Fin m → F =>
      ((MvPolynomial.eval z P = (originPoly z).eval 1) ∧ z ≠ 0) ∨ z = 0) fun z hz => ?_) ?_
    · by_cases hz0 : z = 0
      · exact Or.inr hz0
      · exact Or.inl ⟨hz, hz0⟩
    · exact eventProb_or_le _ _
  have hmono : eventProb (fun w : Fin m → F =>
      (MvPolynomial.eval (i • w) P = (originPoly w).eval i) ∧ w ≠ 0)
      ≤ eventProb (fun w : Fin m → F =>
          MvPolynomial.eval (i • w) P = (originPoly w).eval i) :=
    eventProb_mono fun w hw => hw.1
  have hzero := eventProb_eq_zero_le (F := F) (m := m) hm
  rw [htransfer] at hmono
  linarith

/-- **(8)** of App. A.2: the two-parameter agreement probability dominates
`(1 - 1/|𝔽|)` times the origin-line agreement probability, up to the degenerate direction. -/
theorem eventProb_dilationAgree_ge (P : MvPolynomial (Fin m) F)
    (originPoly : (Fin m → F) → Polynomial F) (hres : IsOriginRescaling originPoly)
    (hm : 1 ≤ m) :
    (1 - 1 / (Fintype.card F : ℝ)) *
        (eventProb (fun z : Fin m → F => MvPolynomial.eval z P = (originPoly z).eval 1)
          - 1 / (Fintype.card F : ℝ))
      ≤ eventProb (fun s : F × (Fin m → F) =>
          MvPolynomial.eval (s.1 • s.2) P = (originPoly s.2).eval s.1) := by
  classical
  have hfub := eventProb_prod_eq_avg_left (fun (i : F) (w : Fin m → F) =>
    MvPolynomial.eval (i • w) P = (originPoly w).eval i)
  rw [hfub]
  refine one_sub_inv_mul_le_avg (0 : F) _ _ (fun i => eventProb_nonneg _) fun i hi => ?_
  exact eventProb_fiber_dilationAgree_ge P originPoly hres hm hi

/-- Solving `(1 - 1/q)·(A - 1/q) ≤ x` for `A`. -/
theorem le_add_inv_of_one_sub_inv_mul_le {q A x : ℝ} (hq : 1 < q)
    (h : (1 - 1 / q) * (A - 1 / q) ≤ x) : A ≤ x * q / (q - 1) + 1 / q := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hq0)
  have heq : (1 - 1 / q) * (A - 1 / q) * q = (A - 1 / q) * (q - 1) := by
    field_simp
  rw [heq] at hmul
  have h3 : A - 1 / q ≤ x * q / (q - 1) := (le_div_iff₀ hq1).mpr hmul
  linarith

/-- The numeric threshold of App. A.2: at `|𝔽| ≥ 6·md` and `md ≥ 2`, the
bound `2md/(|𝔽|-1) + 1/|𝔽|` is below `1/2`. -/
theorem two_mul_div_add_inv_le_half {k q : ℝ} (hk : 2 ≤ k) (hq : 6 * k ≤ q) :
    2 * k / (q - 1) + 1 / q ≤ 1 / 2 := by
  have hq12 : (12 : ℝ) ≤ q := by linarith
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  have hk1 : (0 : ℝ) < 6 * k - 1 := by linarith
  have hk0 : (0 : ℝ) < 6 * k := by linarith
  have h1 : 2 * k / (q - 1) ≤ 2 * k / (6 * k - 1) :=
    div_le_div_of_nonneg_left (by linarith) hk1 (by linarith)
  have h2 : 1 / q ≤ 1 / (6 * k) := one_div_le_one_div_of_le hk0 (by linarith)
  have h3 : 2 * k / (6 * k - 1) + 1 / (6 * k) ≤ 1 / 2 := by
    rw [div_add_div _ _ (ne_of_gt hk1) (ne_of_gt hk0),
      div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (k - 2)]
  linarith

/-- **(c)** The degree collapse (App. A.2): a polynomial of total degree
at most `m·d` that agrees with a degree-`≤ d` origin-lines oracle on more than half of `𝔽^m` has
total degree at most `d`. -/
theorem totalDegree_le_of_originAgree {d : ℕ} (P : MvPolynomial (Fin m) F)
    (originPoly : (Fin m → F) → Polynomial F)
    (hdeg : ∀ z, (originPoly z).natDegree ≤ d) (hres : IsOriginRescaling originPoly)
    (hm : 1 ≤ m) (hmd : P.totalDegree ≤ m * d)
    (hcard : 6 * (m * d) ≤ Fintype.card F)
    (hA : 1 / 2 < eventProb (fun z : Fin m → F =>
      MvPolynomial.eval z P = (originPoly z).eval 1)) :
    P.totalDegree ≤ d := by
  classical
  by_contra hcon0
  have hcon : d < P.totalDegree := not_le.mp hcon0
  -- `d < P.totalDegree ≤ m·d` forces `d ≥ 1` and `m ≥ 2`, hence `m·d ≥ 2`.
  have hlt : d < m * d := lt_of_lt_of_le hcon hmd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h] at hlt
    · exact h
  have hm2 : 2 ≤ m := by
    by_contra hm0
    have hm' : m < 2 := not_le.mp hm0
    interval_cases m
    · simp at hlt
  have hk2 : 2 ≤ m * d := le_trans (by norm_num) (Nat.mul_le_mul hm2 hd1)
  have hk : (2 : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast hk2
  have hq : 6 * ((m * d : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  -- (7) ≤ 2·d'/|𝔽| and (7) ≥ (1 - 1/|𝔽|)·(A - 1/|𝔽|).
  have hup := eventProb_dilationAgree_le P originPoly hdeg hcon
  have hdown := eventProb_dilationAgree_ge P originPoly hres hm
  have hcomb := le_trans hdown hup
  have hsolve := le_add_inv_of_one_sub_inv_mul_le hq1 hcomb
  have hsimp : 2 * (P.totalDegree : ℝ) / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) /
      ((Fintype.card F : ℝ) - 1) = 2 * (P.totalDegree : ℝ) / ((Fintype.card F : ℝ) - 1) := by
    field_simp
  rw [hsimp] at hsolve
  have hDk : (P.totalDegree : ℝ) ≤ ((m * d : ℕ) : ℝ) := by exact_mod_cast hmd
  have hmono : 2 * (P.totalDegree : ℝ) / ((Fintype.card F : ℝ) - 1) ≤
      2 * ((m * d : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hthr := two_mul_div_add_inv_le_half hk hq
  linarith

variable [Nonempty Y]

/-! ### (d) Theorem A.6 (App. A.2)

> Assume `|𝔽| ≥ 6md`, `|𝔽| ≥ 2¹⁰⁰ · m log|𝔽|`, and `λ ≤ 1/(2¹⁰⁰ · m log|𝔽|)`.  Let `S ⊆ 𝔽^m` be
> a `λ`-biased set.  If `Pr[AugLDTest_S^{f,g} accepts] ≥ 1 - δ`, then `f` is `2⁴⁰δ`-close to
> degree-`d`. -/

/-- The error count of App. A.2: for `0 < δ ≤ 2^{-40}` the two error terms
`2³¹δ` (the distance to `f'`) and `2δ` (the origin-line test) leave `f'` agreeing with the oracle on
more than half of `𝔽^m`. -/
theorem half_lt_one_sub_budget {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2 ^ 40) :
    1 / 2 < 1 - (2 ^ 30 * (2 * δ) + 2 * δ) := by
  nlinarith

/-- **(d) Theorem A.6** of GLRSW, the claim of BSVW §4.1: under the hypotheses of
`exists_lowDegreeAnalysis'` together with `6·m·d ≤ |𝔽|` and an origin-lines oracle of degree
`≤ d` satisfying `IsOriginRescaling`, if the augmented test rejects with probability at most
`δ > 0`, then `f` is `2⁴⁰δ`-close to a polynomial of total degree at most `d` (not merely `m·d`). -/
theorem exists_augmentedLowDegreeAnalysis {d : ℕ} {lambda δ : ℝ} (L : LineSystem direction)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F)
    (originPoly : (Fin m → F) → Polynomial F)
    (hL : IsCanonicalLineSystem L) (hdir : ∀ w : Y, direction w ≠ 0)
    (hm : 1 ≤ m) (hd : 5 * d ≤ Fintype.card F) (hdeg : ∀ ℓ, (g ℓ).natDegree ≤ d)
    (hodeg : ∀ z, (originPoly z).natDegree ≤ d) (hres : IsOriginRescaling originPoly)
    (hmd : 6 * (m * d) ≤ Fintype.card F)
    (hFbig : 2 ^ 100 * ((m : ℝ) * fieldBitSize F) ≤ (Fintype.card F : ℝ))
    (hlambda : 0 ≤ lambda)
    (hbias : PCP.BGHSV04.finiteFieldSmallBias (F := F) direction lambda)
    (hlam : lambda ≤ 1 / (2 ^ 100 * ((m : ℝ) * fieldBitSize F)))
    (hcardY : (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ m)
    (hδ0 : 0 < δ)
    (hrej : augRejectionProb L f g originPoly ≤ δ) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d ∧
      eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x P) ≤ 2 ^ 40 * δ := by
  classical
  -- App. A.2: at `δ > 2^{-40}` the conclusion is vacuous.
  by_cases hbig : 1 / 2 ^ 40 < δ
  · refine ⟨0, by simp, ?_⟩
    have h1 : eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x (0 : MvPolynomial (Fin m) F))
        ≤ 1 := eventProb_le_one _
    rw [div_lt_iff₀ (by positivity)] at hbig
    linarith
  have hδ40 : δ ≤ 1 / 2 ^ 40 := le_of_not_gt hbig
  -- App. A.2: each of the two tests runs with probability `1/2`.
  have hLD : ldTestRejectionProb L f g ≤ 2 * δ :=
    le_trans (ldTestRejectionProb_le_two_mul_aug L f g originPoly) (by linarith)
  have hOR : originRejectionProb originPoly f ≤ 2 * δ :=
    le_trans (originRejectionProb_le_two_mul_aug L f g originPoly) (by linarith)
  have h30 : 2 * δ ≤ 1 / 2 ^ 30 := by
    have : (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ 31 := by norm_num
    linarith
  -- Theorem 4.1 / Theorem A.7 supplies a degree-`m·d` polynomial `f'`.
  obtain ⟨P, hPdeg, hPclose⟩ := exists_lowDegreeAnalysis' L f g hL hdir hm hd hdeg hFbig hlambda
    hbias hlam hcardY (by linarith : (0 : ℝ) < 2 * δ) h30 hLD
  -- `f'` agrees with the origin-line oracle on more than half of `𝔽^m`.
  have hsplit : eventProb (fun z : Fin m → F =>
      ¬ (MvPolynomial.eval z P = (originPoly z).eval 1)) ≤
      eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x P) +
        eventProb (fun z : Fin m → F => (originPoly z).eval 1 ≠ f z) := by
    refine le_trans (eventProb_mono
      (F := fun z : Fin m → F => f z ≠ MvPolynomial.eval z P ∨ (originPoly z).eval 1 ≠ f z)
      fun z hz => ?_) (eventProb_or_le _ _)
    by_cases h1 : f z = MvPolynomial.eval z P
    · exact Or.inr fun h2 => hz (by rw [← h1, h2])
    · exact Or.inl h1
  have htotal : (1 : ℝ) ≤
      eventProb (fun z : Fin m → F => MvPolynomial.eval z P = (originPoly z).eval 1) +
        eventProb (fun z : Fin m → F => ¬ (MvPolynomial.eval z P = (originPoly z).eval 1)) := by
    have hor := eventProb_or_le
      (fun z : Fin m → F => MvPolynomial.eval z P = (originPoly z).eval 1)
      (fun z : Fin m → F => ¬ (MvPolynomial.eval z P = (originPoly z).eval 1))
    have huniv : eventProb (fun z : Fin m → F =>
        (MvPolynomial.eval z P = (originPoly z).eval 1) ∨
          ¬ (MvPolynomial.eval z P = (originPoly z).eval 1)) = 1 := by
      rw [show (fun z : Fin m → F => (MvPolynomial.eval z P = (originPoly z).eval 1) ∨
          ¬ (MvPolynomial.eval z P = (originPoly z).eval 1)) = fun _ : Fin m → F => True from
        funext fun z => propext ⟨fun _ => trivial, fun _ => em _⟩]
      simp [eventProb_const, propIndicator]
    linarith
  have hA : 1 / 2 <
      eventProb (fun z : Fin m → F => MvPolynomial.eval z P = (originPoly z).eval 1) := by
    have hbudget := half_lt_one_sub_budget hδ0 hδ40
    have hOR' : eventProb (fun z : Fin m → F => (originPoly z).eval 1 ≠ f z) ≤ 2 * δ := hOR
    linarith
  -- The degree collapse.
  have hcollapse : P.totalDegree ≤ d :=
    totalDegree_le_of_originAgree (F := F) (m := m) (d := d)
      P originPoly hodeg hres hm hPdeg hmd hA
  refine ⟨P, hcollapse, ?_⟩
  have : (2 : ℝ) ^ 30 * (2 * δ) ≤ 2 ^ 40 * δ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hδ0.le
  linarith

end

end
end PCP.BSVW03
