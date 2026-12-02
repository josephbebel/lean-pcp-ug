import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import PCP.Polynomial.SchwartzZippel

/-!
# Low-degree functions, domains and LDF-readers (DFKRS Section 2)

This file sets up the basic objects of Dinur–Fischer–Kindler–Raz–Safra, "PCP Characterizations
of NP: Towards a Polynomially-Small Error-Probability" (DFKRS), mostly the definitions of
Section 2, together with the counting and probability lemmas used with them in Sections 3
and 4.

* `LDF F d r`: `[r, d]`-low-degree functions, i.e. multivariate polynomials on `F^d` of total
  degree `≤ r`, with their algebra (`LDF.comp`, `LDF.ofLE`, ...) and the Schwartz–Zippel bound
  `LDF.schwartzZippel` (from `PCP.Polynomial.SchwartzZippel`).
* `Domain F`: the DFKRS domain, with dimension `d`, lower and upper degrees `s ≤ r`, and a finite
  parameter set `D ⊆ F^d`.
* `Domain.IsGoodAssignment` / `Domain.IsFeasibleAssignment`: assignments that agree on the
  parameter set with an LDF of degree `≤ s` (resp. `≤ r`).
* `Domain.IsPermissible`: a candidate LDF is `ρ`-permissible if it agrees with the assignment on
  at least a `ρ`-fraction of the parameter set.
* `Domain.LDFReader` and `Domain.Reader_isSound`: a probabilistic local reader, and its
  `(ρ, ε)`-soundness, which says that for every assignment the reader is `ρ`-erroneous on at
  most an `ε` fraction of random strings.
* The second-moment (Bonferroni) counting bounds behind Claims 4.11 and 4.14
  (`ldf_permissible_count_le`, `DHK.eventProb_count_le`), and probability lemmas for
  Claims 4.8 and 4.13.

The Composition-Recursion (CR) LDF-reader construction of Section 4 is built on these types.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*}

/-! ### Section 2: Low-Degree Functions (LDFs) -/

/-- An `[r, d]`-LDF is a multivariate polynomial in `d` variables over `F`
whose total degree is at most `r`. We package the polynomial together with
the degree bound. -/
structure LDF (F : Type*) [CommSemiring F] (d r : ℕ) where
  /-- The underlying multivariate polynomial. -/
  poly : MvPolynomial (Fin d) F
  /-- Total degree is bounded by `r`. -/
  total_degree_le : poly.totalDegree ≤ r

namespace LDF

variable [CommSemiring F]

/-- Evaluate the LDF at a point `x : Fin d → F`. -/
def eval {d r : ℕ} (p : LDF F d r) (x : Fin d → F) : F :=
  MvPolynomial.eval x p.poly

/-- Two packaged LDFs are equal when their underlying polynomials are equal. -/
theorem eq_of_poly_eq {d r : ℕ} {p q : LDF F d r} (hpoly : p.poly = q.poly) :
    p = q := by
  cases p
  cases q
  simp at hpoly
  cases hpoly
  rfl

/-- Distinct packaged LDFs have distinct underlying polynomials. -/
theorem poly_ne_of_ne {d r : ℕ} {p q : LDF F d r} (hne : p ≠ q) :
    p.poly ≠ q.poly := by
  intro hpoly
  exact hne (eq_of_poly_eq hpoly)

noncomputable instance instDecidableEq {d r : ℕ} : DecidableEq (LDF F d r) :=
  Classical.decEq _

/-- `LDF F d r` is equivalent to the submodule of total-degree-`≤ r`
multivariate polynomials. -/
def equivRestrictTotalDegree (d r : ℕ) :
    LDF F d r ≃ MvPolynomial.restrictTotalDegree (Fin d) F r where
  toFun p := ⟨p.poly,
    (MvPolynomial.mem_restrictTotalDegree (Fin d) r p.poly).mpr p.total_degree_le⟩
  invFun p := ⟨p.1,
    (MvPolynomial.mem_restrictTotalDegree (Fin d) r p.1).mp p.2⟩
  left_inv p := by
    cases p
    rfl
  right_inv p := by
    cases p
    rfl

omit F [CommSemiring F] in
noncomputable instance instFintype {K : Type*} [Field K] [Fintype K] {d r : ℕ} :
    Fintype (LDF K d r) := by
  have hfin : Finite (MvPolynomial.restrictTotalDegree (Fin d) K r) :=
    Module.finite_of_finite K
  letI : Fintype (MvPolynomial.restrictTotalDegree (Fin d) K r) := Fintype.ofFinite _
  exact Fintype.ofEquiv _ (equivRestrictTotalDegree (F := K) d r).symm

/-- The zero LDF: the constant polynomial zero. -/
def zero (d r : ℕ) : LDF F d r where
  poly := 0
  total_degree_le := by
    rw [MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

@[simp] theorem zero_eval (d r : ℕ) (x : Fin d → F) : (zero d r : LDF F d r).eval x = 0 := by
  unfold eval zero
  simp

/-- The constant LDF of value `c` (degree ≤ any `r`). -/
def const (d r : ℕ) (c : F) : LDF F d r where
  poly := MvPolynomial.C c
  total_degree_le := by
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

@[simp] theorem const_eval (d r : ℕ) (c : F) (x : Fin d → F) :
    (const d r c : LDF F d r).eval x = c := by
  unfold const eval
  simp

/-- Promote an LDF of degree `r₁ ≤ r₂` to an LDF of degree `r₂`. -/
def ofLE {d r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p : LDF F d r₁) : LDF F d r₂ where
  poly := p.poly
  total_degree_le := p.total_degree_le.trans h

@[simp] theorem ofLE_eval {d r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (p : LDF F d r₁)
    (x : Fin d → F) : (p.ofLE h).eval x = p.eval x := rfl

/-- The sum of two LDFs of degree `≤ r` is itself an LDF of degree `≤ r`. -/
def add {d r : ℕ} (p q : LDF F d r) : LDF F d r where
  poly := p.poly + q.poly
  total_degree_le :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le p.total_degree_le q.total_degree_le)

@[simp] theorem add_eval {d r : ℕ} (p q : LDF F d r) (x : Fin d → F) :
    (p.add q).eval x = p.eval x + q.eval x := by
  unfold add eval
  simp [MvPolynomial.eval_add]

/-- Scalar-multiply an LDF by `c : F`. The degree bound is preserved since
multiplying by a constant has total degree 0. -/
def smul {d r : ℕ} (c : F) (p : LDF F d r) : LDF F d r where
  poly := MvPolynomial.C c * p.poly
  total_degree_le := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact p.total_degree_le

@[simp] theorem smul_eval {d r : ℕ} (c : F) (p : LDF F d r) (x : Fin d → F) :
    (smul c p : LDF F d r).eval x = c * p.eval x := by
  unfold smul eval
  simp

end LDF

/-- The difference of two LDFs of degree `≤ r` is itself an LDF of degree
`≤ r` (requires `CommRing F` for negation). -/
def LDF.sub {F : Type*} [CommRing F] {d r : ℕ} (p q : LDF F d r) : LDF F d r where
  poly := p.poly - q.poly
  total_degree_le := by
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le p.total_degree_le ?_)
    rw [MvPolynomial.totalDegree_neg]
    exact q.total_degree_le

@[simp] theorem LDF.sub_eval {F : Type*} [CommRing F] {d r : ℕ}
    (p q : LDF F d r) (x : Fin d → F) :
    (p.sub q).eval x = p.eval x - q.eval x := by
  unfold LDF.sub LDF.eval
  simp

/-- Schwartz–Zippel for LDFs: for a non-zero degree-`r` LDF over a finite
field, the fraction of zeros is at most `r/|F|`. Lifts the multivariate
Schwartz–Zippel from `PCP.Polynomial.SchwartzZippel`. -/
theorem LDF.schwartzZippel {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (p : LDF F d r) (hp : p.poly ≠ 0) :
    Probability.eventProb (fun x : Fin d → F => p.eval x = 0) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  refine le_trans (PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card p.poly hp) ?_
  apply div_le_div_of_nonneg_right
  · exact_mod_cast p.total_degree_le
  · positivity

/-- For two distinct degree-`r` LDFs over a finite field, the fraction of
inputs where they agree is bounded by `r/|F|`. -/
theorem LDF.disagree_fraction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} {p q : LDF F d r} (hpq : p.poly ≠ q.poly) :
    Probability.eventProb (fun x : Fin d → F => p.eval x = q.eval x) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  have h_diff_ne_zero : (p.sub q).poly ≠ 0 := by
    show p.poly - q.poly ≠ 0
    rwa [sub_ne_zero]
  have h_eq : (fun x : Fin d → F => p.eval x = q.eval x) =
      (fun x : Fin d → F => (p.sub q).eval x = 0) := by
    funext x
    apply propext
    rw [LDF.sub_eval]
    exact ⟨fun h => sub_eq_zero_of_eq h, fun h => sub_eq_zero.mp h⟩
  rw [h_eq]
  exact LDF.schwartzZippel (p.sub q) h_diff_ne_zero

/-- **Composition-degree bound** (the restriction-property core of DFKRS
Proposition 4.19). Substituting each variable of `g` by a polynomial `ψ i` of
total degree `≤ D` produces a polynomial of total degree `≤ g.totalDegree · D`.

This is the degree computation behind the *restriction property* of an extension:
if `g` is the encoding LDF over `G` (degree `r(G)`) and the gluing `φ` substitutes
each variable by a monomial of degree `≤ D = b^{t-1}`, then the restriction `g ∘ φ`
has degree `≤ r(G)·b^{t-1} = r(F)`, a feasible assignment for `F`. -/
theorem MvPolynomial.totalDegree_aeval_le {σ τ R : Type*} [CommSemiring R]
    (ψ : σ → MvPolynomial τ R) (g : MvPolynomial σ R) {D : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ D) :
    (MvPolynomial.aeval ψ g).totalDegree ≤ g.totalDegree * D := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  -- the `d`-th term is `C (g.coeff d) * ∏ i ∈ d.support, ψ i ^ d i`
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (algebraMap R (MvPolynomial τ R) (g.coeff d)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
  rw [hC, Nat.zero_add]
  -- ∏ i ∈ d.support, (ψ i)^(d i) has totalDegree ≤ (∑ i ∈ d.support, d i) * D
  have hprod :
      (∏ i ∈ d.support, (ψ i) ^ d i).totalDegree ≤ (∑ i ∈ d.support, d i) * D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro i _
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul (le_refl (d i)) (hψ i)
  refine hprod.trans ?_
  -- (∑ i ∈ d.support, d i) * D ≤ g.totalDegree * D
  have h_deg : (∑ i ∈ d.support, d i) ≤ g.totalDegree := by
    have := MvPolynomial.le_totalDegree (p := g) hd
    simpa [Finsupp.sum] using this
  exact Nat.mul_le_mul h_deg (le_refl D)

/-- Evaluating a substitution `aeval ψ p` at a point `x` equals evaluating `p` at
the point `i ↦ (ψ i).eval x`. This is the gluing-composition identity
`(g ∘ φ)(x) = g(φ(x))` with `φ x = fun i => (ψ i).eval x`. -/
theorem MvPolynomial.eval_aeval_comp {F : Type*} [CommSemiring F] {d₁ d₂ : ℕ}
    (ψ : Fin d₂ → MvPolynomial (Fin d₁) F) (p : MvPolynomial (Fin d₂) F)
    (x : Fin d₁ → F) :
    MvPolynomial.eval x (MvPolynomial.aeval ψ p) =
    MvPolynomial.eval (fun i => MvPolynomial.eval x (ψ i)) p := by
  have h1 : MvPolynomial.eval x (MvPolynomial.aeval ψ p) =
      MvPolynomial.aeval x (MvPolynomial.aeval ψ p) :=
    (congrFun (MvPolynomial.aeval_eq_eval x) _).symm
  rw [h1, MvPolynomial.comp_aeval_apply]
  simp only [MvPolynomial.aeval_eq_eval]

/-- **Composition of an LDF with a polynomial gluing.** Substituting each variable
of `g : LDF F d₂ r₂` by a polynomial `ψ i` of total degree `≤ D` yields an LDF of
degree `≤ r₂·D`. This is the restriction `g ∘ φ` of an extension, where the gluing
is `φ x = fun i => (ψ i).eval x`. -/
def LDF.comp {F : Type*} [CommSemiring F] {d₁ d₂ r₂ D : ℕ}
    (g : LDF F d₂ r₂) (ψ : Fin d₂ → MvPolynomial (Fin d₁) F)
    (hψ : ∀ i, (ψ i).totalDegree ≤ D) : LDF F d₁ (r₂ * D) where
  poly := MvPolynomial.aeval ψ g.poly
  total_degree_le :=
    (MvPolynomial.totalDegree_aeval_le ψ g.poly hψ).trans
      (Nat.mul_le_mul g.total_degree_le (le_refl D))

@[simp] theorem LDF.comp_eval {F : Type*} [CommSemiring F] {d₁ d₂ r₂ D : ℕ}
    (g : LDF F d₂ r₂) (ψ : Fin d₂ → MvPolynomial (Fin d₁) F)
    (hψ : ∀ i, (ψ i).totalDegree ≤ D) (x : Fin d₁ → F) :
    (g.comp ψ hψ).eval x = g.eval (fun i => MvPolynomial.eval x (ψ i)) := by
  show MvPolynomial.eval x (MvPolynomial.aeval ψ g.poly) = _
  exact MvPolynomial.eval_aeval_comp ψ g.poly x

/-- The MvPolynomial `∑_j X_j · e_j` for given coefficients `e : Fin m → F`. -/
def MvPolynomial.linearComb {F : Type*} [CommSemiring F] {m : ℕ} (e : Fin m → F) :
    MvPolynomial (Fin m) F :=
  ∑ j : Fin m, MvPolynomial.X j * MvPolynomial.C (e j)

theorem MvPolynomial.linearComb_eval {F : Type*} [CommSemiring F] {m : ℕ}
    (e : Fin m → F) (c : Fin m → F) :
    MvPolynomial.eval c (MvPolynomial.linearComb e) = ∑ j : Fin m, c j * e j := by
  unfold MvPolynomial.linearComb
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl ?_
  intros j _
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

theorem MvPolynomial.linearComb_totalDegree_le
    {F : Type*} [CommSemiring F] [Nontrivial F] {m : ℕ} (e : Fin m → F) :
    (MvPolynomial.linearComb e).totalDegree ≤ 1 := by
  unfold MvPolynomial.linearComb
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intros j _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem MvPolynomial.linearComb_ne_zero {F : Type*} [CommSemiring F] {m : ℕ}
    (e : Fin m → F) (he : ∃ j, e j ≠ 0) :
    MvPolynomial.linearComb e ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := he
  intro hp_eq
  apply hj₀
  have h_eval :
      MvPolynomial.eval (fun j => if j = j₀ then (1 : F) else 0)
        (MvPolynomial.linearComb e) = e j₀ := by
    rw [MvPolynomial.linearComb_eval]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intros j _ hjne; simp [hjne]
    · intros hne; exact absurd (Finset.mem_univ j₀) hne
  rw [hp_eq] at h_eval
  simp at h_eval
  exact h_eval.symm

/-- **Linearization extension property** (DFKRS Proposition 4.20 core). Every
multivariate polynomial `f` over `Fin d` factors through a *linear* polynomial `g`
in `t = |f.support|` variables, composed with the monomial-evaluation map
`φ x = (m₁(x), …, m_t(x))`: there is a linear `g` (totalDegree ≤ 1) and a map `φ`
with `g.eval (φ x) = f.eval x` for all `x`.

This is exactly the encoding `g ∘ φ = f` in the proof of DFKRS Proposition 4.20:
the encoding LDF `g = ∑ᵢ γᵢ Xᵢ` is linear, where `γᵢ` are the coefficients of `f`
and the gluing map `φ` records the values of the monomials of `f`. -/
theorem MvPolynomial.exists_linearization
    {F : Type*} [CommSemiring F] [Nontrivial F] {d : ℕ}
    (f : MvPolynomial (Fin d) F) :
    ∃ (t : ℕ) (g : MvPolynomial (Fin t) F) (φ : (Fin d → F) → (Fin t → F)),
      g.totalDegree ≤ 1 ∧ ∀ x : Fin d → F, MvPolynomial.eval (φ x) g = MvPolynomial.eval x f := by
  classical
  let t := f.support.card
  let e : Fin t ≃ ↥f.support := (f.support.equivFin).symm
  refine ⟨t,
    MvPolynomial.linearComb (fun i : Fin t => (f).coeff (e i).1),
    fun x i => ∏ j ∈ (e i).1.support, x j ^ (e i).1 j, ?_, ?_⟩
  · exact MvPolynomial.linearComb_totalDegree_le _
  · intro x
    rw [MvPolynomial.linearComb_eval, MvPolynomial.eval_eq]
    rw [← Finset.sum_coe_sort f.support
          (fun d => (f).coeff (d) * ∏ j ∈ d.support, x j ^ d j)]
    rw [← Equiv.sum_comp e
          (fun d : ↥f.support =>
            (f).coeff (d.1) * ∏ j ∈ d.1.support, x j ^ d.1 j)]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- **Random linear combination probability**: For coefficients `e : Fin m → F`
with at least one non-zero entry, the probability that a uniformly random
`c : Fin m → F` satisfies `∑_j c_j · e_j = 0` is at most `1/|F|`.

This is the core soundness fact underlying DFKRS Proposition 3.7 (conjunction
replacement): if any equation in a conjunction is violated, a random linear
combination is satisfied with probability at most `1/|F|`. -/
theorem random_linearComb_eq_zero_prob_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (e : Fin m → F) (he : ∃ j, e j ≠ 0) :
    Probability.eventProb (fun c : Fin m → F => (∑ j, c j * e j) = 0) ≤
      1 / (Fintype.card F : ℝ) := by
  have h_event_eq :
      (fun c : Fin m → F => (∑ j, c j * e j) = 0) =
      (fun c => MvPolynomial.eval c (MvPolynomial.linearComb e) = 0) := by
    funext c
    apply propext
    rw [MvPolynomial.linearComb_eval]
  rw [h_event_eq]
  refine le_trans
    (PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card _
      (MvPolynomial.linearComb_ne_zero e he)) ?_
  apply div_le_div_of_nonneg_right
  · exact_mod_cast MvPolynomial.linearComb_totalDegree_le e
  · positivity

/-- Combinatorial pointwise inequality: `2n ≤ 2 + n(n-1)` for `n ∈ ℕ`, i.e.,
`(n-1)(n-2) ≥ 0`. This is the integer Bonferroni pointwise inequality. -/
theorem Nat.two_mul_le_two_add_self_mul_self_sub_one (n : ℕ) :
    2 * n ≤ 2 + n * (n - 1) := by
  rcases n with _ | _ | n
  · simp
  · simp
  · show 2 * (n + 2) ≤ 2 + (n + 2) * (n + 2 - 1)
    have h : (n + 2) - 1 = n + 1 := by omega
    rw [h]
    nlinarith

/-! ### Power-substitution monomial identity (DFKRS Proposition 4.19 core)

The algebraic heart of the power-substitution extension: replacing powers of a
variable by auxiliary variables. If `v_{(i,l)}` represents `u^{b^l}`, then a
monomial `∏_l v_{(i,l)}^{e_l}` of bounded degree evaluates to `u^j`, where
`j = ∑_l e_l · b^l` is the base-`b` representation of `j`. -/

/-- **Power-substitution monomial identity.** For a commutative-monoid element `u`,
base `b`, and digit tuple `e : Fin t → ℕ`, raising `u` to `∑ᵢ eᵢ·bⁱ` equals the
product of the auxiliary powers `(u^{bⁱ})^{eᵢ}`.

Setting the auxiliary variable `v_i = u^{bⁱ}`, the monomial `∏ᵢ vᵢ^{eᵢ}` evaluates
to `u^j` with `j = ∑ᵢ eᵢ·bⁱ`. This is exactly the substitution
`m_{(i,j)} ∘ φ = uᵢʲ` in the proof of DFKRS Proposition 4.19. -/
theorem pow_eq_prod_pow_pow {M : Type*} [CommMonoid M] {t : ℕ} (u : M) (b : ℕ)
    (e : Fin t → ℕ) :
    u ^ (∑ i : Fin t, e i * b ^ (i : ℕ)) = ∏ i : Fin t, (u ^ b ^ (i : ℕ)) ^ e i := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [← pow_mul, Nat.mul_comm]

/-- Base-`b` digit form of the power-substitution identity: any `j ≤ s` whose
base-`b` digits are `e : Fin t → ℕ` (with `∑ᵢ eᵢ·bⁱ = j`) satisfies
`u^j = ∏ᵢ (u^{bⁱ})^{eᵢ}`. This packages `pow_eq_prod_pow_pow` against an explicit
base-`b` representation `hj`. -/
theorem pow_eq_prod_pow_pow_of_digits {M : Type*} [CommMonoid M] {t : ℕ} (u : M)
    (b j : ℕ) (e : Fin t → ℕ) (hj : j = ∑ i : Fin t, e i * b ^ (i : ℕ)) :
    u ^ j = ∏ i : Fin t, (u ^ b ^ (i : ℕ)) ^ e i := by
  rw [hj]; exact pow_eq_prod_pow_pow u b e

/-- Power-substitution degree bound (DFKRS Proposition 4.19, `s(G)` computation).
A base-`b` digit tuple `e : Fin t → ℕ` with each digit `≤ b - 1` has total digit
sum at most `t·(b-1)`. The substituted monomial `∏ᵢ vᵢ^{eᵢ}` thus has degree
`≤ t·(b-1)`, giving the lower-degree parameter `s(G) = d(F)·t·(b-1)`. -/
theorem sum_digits_le_card_mul {t b : ℕ} (e : Fin t → ℕ) (he : ∀ i, e i ≤ b - 1) :
    ∑ i : Fin t, e i ≤ t * (b - 1) := by
  calc ∑ i : Fin t, e i
      ≤ (Finset.univ : Finset (Fin t)).card • (b - 1) :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => he i)
    _ = t * (b - 1) := by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The conjunction `p.eval x = a x ∧ q.eval x = a x` implies `p.eval x = q.eval x`,
so for distinct LDFs `p, q ∈ LDF F d r` over a finite field, the probability of
the conjunction is bounded by `r/|F|`. -/
theorem LDF.conjunction_eventProb_le_disagree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (a : (Fin d → F) → F) {p q : LDF F d r} (hpq : p.poly ≠ q.poly) :
    Probability.eventProb (fun x : Fin d → F => p.eval x = a x ∧ q.eval x = a x) ≤
    (r : ℝ) / (Fintype.card F : ℝ) := by
  refine le_trans (Probability.eventProb_mono ?_) (LDF.disagree_fraction hpq)
  intro x ⟨hp, hq⟩
  rw [hp, hq]

/-! ### Combinatorial helpers for Bonferroni-style counting (Claim 4.14) -/

/-- `eventProb` as `(filter card) / |Ω|`. -/
theorem DHK.eventProb_eq_card_filter_div {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E =
    ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold Probability.eventProb Probability.avg
  congr 1
  -- The classical `Decidable` instance in `eventProb` agrees with the given one.
  have h_eq : (fun ω : Ω => @ite ℝ (E ω) (Classical.propDecidable (E ω)) 1 0) =
              (fun ω : Ω => @ite ℝ (E ω) (inferInstance) 1 0) := by
    funext ω
    congr 1
  rw [h_eq, Finset.sum_boole]

/-- `eventProb` is invariant under reindexing the sample space by an equivalence
(a bijection preserves the uniform distribution). -/
theorem DHK.eventProb_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) :
    Probability.eventProb (fun a => P (e a)) = Probability.eventProb P := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun b => if P b then (1 : ℝ) else 0)

/-- Union bound by cardinality: if each of `card ι` events has probability `≤ α`, their
union has probability `≤ (card ι)·α`. -/
theorem DHK.eventProb_exists_le_card_mul {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (E : ι → Ω → Prop) {α : ℝ} (hα : ∀ i, Probability.eventProb (E i) ≤ α) :
    Probability.eventProb (fun ω => ∃ i, E i ω) ≤ (Fintype.card ι : ℝ) * α := by
  refine (Probability.eventProb_exists_le_sum E).trans ?_
  calc ∑ i, Probability.eventProb (E i)
      ≤ ∑ _i : ι, α := Finset.sum_le_sum (fun i _ => hα i)
    _ = (Fintype.card ι : ℝ) * α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Two-event union bound for `eventProb`. -/
theorem DHK.eventProb_or_le {Ω : Type*} [Fintype Ω] (A B : Ω → Prop) :
    Probability.eventProb (fun ω => A ω ∨ B ω) ≤ Probability.eventProb A + Probability.eventProb B := by
  have h := Probability.eventProb_union3_le (Bad := fun ω => A ω ∨ B ω) (A := A) (B := B)
    (C := fun _ => False) (fun ω hω => by tauto)
  rw [Probability.eventProb_false] at h
  linarith

/-- Marginalization: an event depending only on the first coordinate of a product
sample space has the same probability as over that coordinate alone. -/
theorem DHK.eventProb_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (Q : α → Prop) :
    Probability.eventProb (fun p : α × β => Q p.1) = Probability.eventProb Q := by
  classical
  unfold Probability.eventProb Probability.avg
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  have hβ : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : ∀ a, (∑ _b : β, (if Q a then (1 : ℝ) else 0)) =
      (Fintype.card β : ℝ) * (if Q a then (1 : ℝ) else 0) := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hsum]
  rw [← Finset.mul_sum, Nat.cast_mul, mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ),
      mul_div_mul_left _ _ (ne_of_gt hβ)]

/-- **Uniform base ⟹ uniform point** (the exact-uniformity core of DFKRS Claim 4.13).
For *any* shift map `shift : Rest → V` over an additive group `V`, sampling a uniform
base point and translating by `shift` of arbitrary auxiliary data yields a uniformly
distributed point: `Pr_{(base, rest)}[Q (base + shift rest)] = Pr_base[Q base]`.

Instantiated with `V = Fin d → F` and `shift` the direction-combination of an affine
flat (plane: `s·dir₁ + t·dir₂`; or a `(k+2)`-subspace), this says a point on a
uniform-base affine flat is exactly uniform, so the only statistical-distance slack in
Claim 4.13 comes from the *subspace selection* (`SubSp(R)`), not the point. -/
theorem DHK.eventProb_add_shift_eq {V : Type*} [AddCommGroup V] [Fintype V]
    {Rest : Type*} [Fintype Rest] [Nonempty Rest]
    (shift : Rest → V) (Q : V → Prop) :
    Probability.eventProb (fun br : V × Rest => Q (br.1 + shift br.2)) = Probability.eventProb Q := by
  classical
  let e : V × Rest ≃ V × Rest :=
    { toFun := fun br => (br.1 + shift br.2, br.2)
      invFun := fun br => (br.1 - shift br.2, br.2)
      left_inv := fun br => by simp
      right_inv := fun br => by simp }
  rw [show (fun br : V × Rest => Q (br.1 + shift br.2)) =
        (fun br => (fun p : V × Rest => Q p.1) (e br)) from rfl,
      DHK.eventProb_comp_equiv e (fun p : V × Rest => Q p.1)]
  exact DHK.eventProb_fst Q

/-- `(filter P).offDiag = offDiag.filter (P ∧ P)`. -/
theorem Finset.offDiag_filter {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).offDiag = s.offDiag.filter (fun pq => p pq.1 ∧ p pq.2) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_offDiag, Finset.mem_filter]
  tauto

/-- `|s.filter p| · (|s.filter p| - 1) = |(s.filter p).offDiag|`. -/
theorem Finset.card_filter_mul_card_filter_sub_one_eq_offDiag_card
    {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card * ((s.filter p).card - 1) = (s.filter p).offDiag.card := by
  rw [Finset.offDiag_card]
  -- s.card * s.card - s.card = s.card * (s.card - 1)
  rcases Nat.eq_zero_or_pos (s.filter p).card with h | h
  · simp [h]
  · rw [Nat.mul_sub_one]

/-- Sum-swap form: `∑_ω (s.filter (P · ω)).card = ∑_a (univ.filter (P a)).card` (as ℕ). -/
theorem Finset.sum_card_filter_swap
    {α β : Type*} [Fintype β] [DecidableEq α] (s : Finset α) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ b : β, (s.filter (fun a => P a b)).card =
    ∑ a ∈ s, ((Finset.univ : Finset β).filter (fun b => P a b)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

/-- For a Finset `fs` of LDFs over a finite field with pairwise distinct polynomials, twice
the total measure of the agreement sets `A_p = {x : p.eval x = a x}` is at most `2` plus
`|fs|(|fs| - 1) · r/|F|`.  This is the Bonferroni-style counting inequality behind DFKRS
Claim 4.14 (at most `2/ρ` `ρ`-permissible LDFs). -/
theorem ldf_two_mul_eventProb_sum_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (a : (Fin d → F) → F)
    (fs : Finset (LDF F d r))
    (h_distinct : ∀ p ∈ fs, ∀ q ∈ fs, p ≠ q → p.poly ≠ q.poly) :
    2 * ∑ p ∈ fs, Probability.eventProb (fun x : Fin d → F => p.eval x = a x) ≤
    2 + (fs.card * (fs.card - 1) : ℕ) * ((r : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  have hΩ : Nonempty (Fin d → F) := ⟨fun _ => 0⟩
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin d → F) : ℝ) := by exact_mod_cast Fintype.card_pos
  -- each `eventProb` is a filter count divided by `N = |F|^d`
  have h_eP : ∀ p : LDF F d r,
      Probability.eventProb (fun ω : Fin d → F => p.eval ω = a ω) =
      ((Finset.univ.filter (fun ω : Fin d → F => p.eval ω = a ω)).card : ℝ) /
        (Fintype.card (Fin d → F) : ℝ) :=
    fun p => DHK.eventProb_eq_card_filter_div _
  -- swap the sums: `∑_p |A_p| = ∑_ω #{p ∈ fs : p(ω) = a(ω)}`
  have h_sum_eP :
      ∑ p ∈ fs, Probability.eventProb (fun ω : Fin d → F => p.eval ω = a ω) =
      (∑ ω : Fin d → F, ((fs.filter (fun p => p.eval ω = a ω)).card : ℝ)) /
        (Fintype.card (Fin d → F) : ℝ) := by
    rw [Finset.sum_congr rfl (fun p _ => h_eP p), ← Finset.sum_div]
    congr 1
    exact_mod_cast (Finset.sum_card_filter_swap fs (fun p ω => p.eval ω = a ω)).symm
  -- two distinct LDFs both agree with `a` with probability at most `r/|F|`
  have h_per_pair : ∀ pq ∈ fs.offDiag,
      Probability.eventProb (fun ω : Fin d → F => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
    intros pq hpq
    rw [Finset.mem_offDiag] at hpq
    obtain ⟨hpq1, hpq2, hpq_ne⟩ := hpq
    exact LDF.conjunction_eventProb_le_disagree a (h_distinct _ hpq1 _ hpq2 hpq_ne)
  -- pointwise in `ω`: `2k ≤ 2 + k(k-1)`, where `k(k-1)` counts ordered pairs agreeing at `ω`
  have h_pointwise : ∀ ω : Fin d → F,
      2 * (fs.filter (fun p => p.eval ω = a ω)).card ≤
      2 + (fs.offDiag.filter
        (fun pq : LDF F d r × LDF F d r => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)).card := by
    intro ω
    have h_pw :=
      Nat.two_mul_le_two_add_self_mul_self_sub_one (fs.filter (fun p => p.eval ω = a ω)).card
    rw [Finset.card_filter_mul_card_filter_sub_one_eq_offDiag_card,
        Finset.offDiag_filter] at h_pw
    exact h_pw
  -- sum over `ω` and swap the sums on the pair side
  have h_summed_nat :
      2 * ∑ ω : Fin d → F, (fs.filter (fun p => p.eval ω = a ω)).card ≤
      2 * Fintype.card (Fin d → F) +
        ∑ pq ∈ fs.offDiag, ((Finset.univ.filter
          (fun ω : Fin d → F => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)).card) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun ω _ => h_pointwise ω)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.mul_comm (Fintype.card (Fin d → F)) 2]
    rw [show ∑ ω : Fin d → F, (fs.offDiag.filter
            (fun pq : LDF F d r × LDF F d r => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)).card =
        ∑ pq ∈ fs.offDiag, ((Finset.univ.filter
          (fun ω : Fin d → F => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)).card) from
        Finset.sum_card_filter_swap fs.offDiag (fun pq ω => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)]
  have h_summed_real :
      2 * ∑ ω : Fin d → F, ((fs.filter (fun p => p.eval ω = a ω)).card : ℝ) ≤
      2 * (Fintype.card (Fin d → F) : ℝ) +
        ∑ pq ∈ fs.offDiag, ((Finset.univ.filter
          (fun ω : Fin d → F => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)).card : ℝ) := by
    exact_mod_cast h_summed_nat
  have h_per_pair_real : ∀ pq ∈ fs.offDiag,
      ((Finset.univ.filter (fun ω : Fin d → F =>
        pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)).card : ℝ) ≤
      ((r : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card (Fin d → F) : ℝ) := by
    intros pq hpq
    have h_eP_pair :=
      DHK.eventProb_eq_card_filter_div
        (fun ω : Fin d → F => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)
    have h_le := h_per_pair pq hpq
    rw [h_eP_pair] at h_le
    rw [div_le_iff₀ hN_pos] at h_le
    exact h_le
  have h_offDiag_sum_bound :
      ∑ pq ∈ fs.offDiag, ((Finset.univ.filter
        (fun ω : Fin d → F => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)).card : ℝ) ≤
      (fs.offDiag.card : ℝ) *
        (((r : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card (Fin d → F) : ℝ)) := by
    have h_rhs_eq :
        (fs.offDiag.card : ℝ) *
          (((r : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card (Fin d → F) : ℝ)) =
        ∑ _pq ∈ fs.offDiag,
          (((r : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card (Fin d → F) : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h_rhs_eq]
    exact Finset.sum_le_sum h_per_pair_real
  have h_offDiag_card : (fs.offDiag.card : ℝ) = ((fs.card * (fs.card - 1) : ℕ) : ℝ) := by
    rw [Finset.offDiag_card]
    rcases Nat.eq_zero_or_pos fs.card with h | h
    · simp [h]
    · rw [Nat.mul_sub_one]
  rw [h_sum_eP]
  rw [← mul_div_assoc, div_le_iff₀ hN_pos]
  refine h_summed_real.trans ?_
  calc 2 * (Fintype.card (Fin d → F) : ℝ) +
        ∑ pq ∈ fs.offDiag, ((Finset.univ.filter
          (fun ω : Fin d → F => pq.1.eval ω = a ω ∧ pq.2.eval ω = a ω)).card : ℝ)
      ≤ 2 * (Fintype.card (Fin d → F) : ℝ) +
          (fs.offDiag.card : ℝ) *
            (((r : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card (Fin d → F) : ℝ)) := by
        linarith [h_offDiag_sum_bound]
    _ = (2 + ((fs.card * (fs.card - 1) : ℕ) : ℝ) * ((r : ℝ) / (Fintype.card F : ℝ))) *
          (Fintype.card (Fin d → F) : ℝ) := by
        rw [h_offDiag_card]; ring

/-- **DFKRS Claim 4.14 (counting bound, inequality form).** If a Finset `fs` of
pairwise-distinct degree-`r` LDFs are each `ρ`-permissible w.r.t. assignment `a`,
then
  `2 · |fs| · ρ ≤ 2 + |fs|·(|fs|-1) · r/|F|`.
This is the precursor to the paper's `|fs| < 2/ρ` bound, which follows from
this inequality together with sufficient gap between `ρ²` and `r/|F|`. -/
theorem ldf_permissible_count_inequality
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (a : (Fin d → F) → F) (ρ : ℝ)
    (fs : Finset (LDF F d r))
    (h_distinct : ∀ p ∈ fs, ∀ q ∈ fs, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ fs, ρ ≤ Probability.eventProb (fun ω : Fin d → F => p.eval ω = a ω)) :
    2 * (fs.card : ℝ) * ρ ≤
    2 + ((fs.card * (fs.card - 1) : ℕ) : ℝ) * ((r : ℝ) / (Fintype.card F : ℝ)) := by
  have h_sum_ge :
      (fs.card : ℝ) * ρ ≤
      ∑ p ∈ fs, Probability.eventProb (fun ω : Fin d → F => p.eval ω = a ω) := by
    have h_const :
        (fs.card : ℝ) * ρ = ∑ _p ∈ fs, ρ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h_const]
    exact Finset.sum_le_sum h_perm
  have h_main := ldf_two_mul_eventProb_sum_le a fs h_distinct
  linarith

/-- **DFKRS Claim 4.14 / Proposition 3.5 (`≤ 2/ρ` permissible LDFs).** If `fs` is a
Finset of pairwise-distinct degree-`r` LDFs each `ρ`-permissible w.r.t. `a`, and
`(|fs|-1)·(r/|F|) ≤ ρ`, then `|fs|·ρ ≤ 2`, i.e. `|fs| ≤ 2/ρ`.

This is the bound on the number of `ρ`-permissible LDFs used in Claim 3.4. The
hypothesis `(|fs|-1)·(r/|F|) ≤ ρ` holds in the paper's regime `ρ > d · (r/|F|)^{c_g}`
(giving `ρ² > 4r/|F|`) for every candidate count up to `2/ρ`. -/
theorem ldf_permissible_count_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (a : (Fin d → F) → F) (ρ : ℝ)
    (fs : Finset (LDF F d r))
    (h_distinct : ∀ p ∈ fs, ∀ q ∈ fs, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ fs, ρ ≤ Probability.eventProb (fun ω : Fin d → F => p.eval ω = a ω))
    (h_gap : ((fs.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ) :
    (fs.card : ℝ) * ρ ≤ 2 := by
  have h_ineq := ldf_permissible_count_inequality a ρ fs h_distinct h_perm
  -- 2·n·ρ ≤ 2 + n(n-1)·R, and n(n-1)·R = n·((n-1)·R) ≤ n·ρ ⟹ n·ρ ≤ 2.
  have h_R_nonneg : (0 : ℝ) ≤ (r : ℝ) / (Fintype.card F : ℝ) := by positivity
  have h_n_nonneg : (0 : ℝ) ≤ (fs.card : ℝ) := by positivity
  have h_prod_le :
      ((fs.card * (fs.card - 1) : ℕ) : ℝ) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤
      (fs.card : ℝ) * ρ := by
    have h_cast : ((fs.card * (fs.card - 1) : ℕ) : ℝ) =
        (fs.card : ℝ) * ((fs.card : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos fs.card with h | h
      · simp [h]
      · rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one]
    rw [h_cast, mul_assoc]
    exact mul_le_mul_of_nonneg_left h_gap h_n_nonneg
  linarith

/-- The agreement-set of an LDF `p` with assignment `a`: the points where
`p.eval ω = a ω`. -/
abbrev ldfAgreeSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d r : ℕ}
    (a : (Fin d → F) → F) (p : LDF F d r) : Finset (Fin d → F) :=
  Finset.univ.filter (fun ω : Fin d → F => p.eval ω = a ω)

/-- The cardinality of an LDF's agreement set, as a multiple of `|Ω|`:
`|A p| = eventProb(p = a) · |Ω|`. -/
theorem ldfAgreeSet_card_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (a : (Fin d → F) → F) (p : LDF F d r) :
    ((ldfAgreeSet a p).card : ℝ) =
    Probability.eventProb (fun ω : Fin d → F => p.eval ω = a ω) *
      (Fintype.card (Fin d → F) : ℝ) := by
  classical
  have : Nonempty (Fin d → F) := ⟨fun _ => 0⟩
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin d → F) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [DHK.eventProb_eq_card_filter_div]
  field_simp [ldfAgreeSet]

/-- Per-pair intersection bound: for distinct LDFs `p, q` over a finite field,
`|A p ∩ A q| ≤ (r/|F|) · |Ω|`. -/
theorem ldfAgreeSet_inter_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (a : (Fin d → F) → F) {p q : LDF F d r} (hpq : p.poly ≠ q.poly) :
    ((ldfAgreeSet a p ∩ ldfAgreeSet a q).card : ℝ) ≤
    ((r : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card (Fin d → F) : ℝ) := by
  classical
  have : Nonempty (Fin d → F) := ⟨fun _ => 0⟩
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin d → F) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_inter_eq :
      ldfAgreeSet a p ∩ ldfAgreeSet a q =
      Finset.univ.filter (fun ω : Fin d → F => p.eval ω = a ω ∧ q.eval ω = a ω) := by
    rw [ldfAgreeSet, ldfAgreeSet, ← Finset.filter_and]
  have h_eP := LDF.conjunction_eventProb_le_disagree a hpq
  rw [DHK.eventProb_eq_card_filter_div] at h_eP
  rw [h_inter_eq]
  rw [div_le_iff₀ hN_pos] at h_eP
  exact h_eP

/-! ### Generic second-moment (Bonferroni) counting bound

The Bonferroni argument behind Claim 4.14 (count of permissible LDFs) and Claim 4.11
(count of planewise-permissible LDFs) is purely about events: a family of events `A i`,
each of probability `≥ ρ`, with small pairwise intersection probability `≤ R`, cannot be
too numerous. The pointwise inequality `2·n ≤ 2 + n(n-1)` (where `n` counts the events
holding at a point) integrates to `2·∑ᵢ Pr[Aᵢ] ≤ 2 + |ι|(|ι|-1)·R`, whence the count
bound `|ι|·ρ ≤ 2` under the gap `(|ι|-1)·R ≤ ρ`. -/

/-- **Generic second-moment inequality.** For a finite family of events with pairwise
intersection probability `≤ R`, `2·∑ᵢ Pr[Aᵢ] ≤ 2 + |ι|(|ι|-1)·R`. -/
theorem DHK.eventProb_two_mul_sum_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty Ω]
    (A : ι → Ω → Prop) {R : ℝ}
    (hpair : ∀ i j, i ≠ j → Probability.eventProb (fun ω => A i ω ∧ A j ω) ≤ R) :
    2 * ∑ i, Probability.eventProb (A i) ≤
    2 + ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) * R := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_sum_eP :
      ∑ i, Probability.eventProb (A i) =
      (∑ ω : Ω, ((Finset.univ.filter (fun i => A i ω)).card : ℝ)) / (Fintype.card Ω : ℝ) := by
    rw [Finset.sum_congr rfl (fun i _ => DHK.eventProb_eq_card_filter_div (A i)), ← Finset.sum_div]
    congr 1
    exact_mod_cast (Finset.sum_card_filter_swap Finset.univ (fun i ω => A i ω)).symm
  have h_pointwise : ∀ ω : Ω,
      2 * (Finset.univ.filter (fun i => A i ω)).card ≤
      2 + ((Finset.univ : Finset ι).offDiag.filter
        (fun pq : ι × ι => A pq.1 ω ∧ A pq.2 ω)).card := by
    intro ω
    have h_pw :=
      Nat.two_mul_le_two_add_self_mul_self_sub_one
        (Finset.univ.filter (fun i => A i ω)).card
    rw [Finset.card_filter_mul_card_filter_sub_one_eq_offDiag_card,
        Finset.offDiag_filter] at h_pw
    exact h_pw
  have h_summed_nat :
      2 * ∑ ω : Ω, (Finset.univ.filter (fun i => A i ω)).card ≤
      2 * Fintype.card Ω +
        ∑ pq ∈ (Finset.univ : Finset ι).offDiag,
          ((Finset.univ.filter (fun ω : Ω => A pq.1 ω ∧ A pq.2 ω)).card) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun ω _ => h_pointwise ω)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.mul_comm (Fintype.card Ω) 2]
    rw [show ∑ ω : Ω, ((Finset.univ : Finset ι).offDiag.filter
            (fun pq : ι × ι => A pq.1 ω ∧ A pq.2 ω)).card =
        ∑ pq ∈ (Finset.univ : Finset ι).offDiag,
          ((Finset.univ.filter (fun ω : Ω => A pq.1 ω ∧ A pq.2 ω)).card) from
        Finset.sum_card_filter_swap (Finset.univ : Finset ι).offDiag
          (fun pq ω => A pq.1 ω ∧ A pq.2 ω)]
  have h_summed_real :
      2 * ∑ ω : Ω, ((Finset.univ.filter (fun i => A i ω)).card : ℝ) ≤
      2 * (Fintype.card Ω : ℝ) +
        ∑ pq ∈ (Finset.univ : Finset ι).offDiag,
          ((Finset.univ.filter (fun ω : Ω => A pq.1 ω ∧ A pq.2 ω)).card : ℝ) := by
    exact_mod_cast h_summed_nat
  have h_per_pair_real : ∀ pq ∈ (Finset.univ : Finset ι).offDiag,
      ((Finset.univ.filter (fun ω : Ω => A pq.1 ω ∧ A pq.2 ω)).card : ℝ) ≤
      R * (Fintype.card Ω : ℝ) := by
    intros pq hpq
    rw [Finset.mem_offDiag] at hpq
    have h_le := hpair pq.1 pq.2 hpq.2.2
    rw [DHK.eventProb_eq_card_filter_div, div_le_iff₀ hN_pos] at h_le
    exact h_le
  have h_offDiag_sum_bound :
      ∑ pq ∈ (Finset.univ : Finset ι).offDiag,
        ((Finset.univ.filter (fun ω : Ω => A pq.1 ω ∧ A pq.2 ω)).card : ℝ) ≤
      ((Finset.univ : Finset ι).offDiag.card : ℝ) * (R * (Fintype.card Ω : ℝ)) := by
    rw [show ((Finset.univ : Finset ι).offDiag.card : ℝ) * (R * (Fintype.card Ω : ℝ)) =
        ∑ _pq ∈ (Finset.univ : Finset ι).offDiag, (R * (Fintype.card Ω : ℝ)) by
      rw [Finset.sum_const, nsmul_eq_mul]]
    exact Finset.sum_le_sum h_per_pair_real
  have h_offDiag_card :
      ((Finset.univ : Finset ι).offDiag.card : ℝ) =
      ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) := by
    rw [Finset.offDiag_card, Finset.card_univ]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp [h]
    · rw [Nat.mul_sub_one]
  rw [h_sum_eP, ← mul_div_assoc, div_le_iff₀ hN_pos]
  refine h_summed_real.trans ?_
  calc 2 * (Fintype.card Ω : ℝ) +
        ∑ pq ∈ (Finset.univ : Finset ι).offDiag,
          ((Finset.univ.filter (fun ω : Ω => A pq.1 ω ∧ A pq.2 ω)).card : ℝ)
      ≤ 2 * (Fintype.card Ω : ℝ) +
          ((Finset.univ : Finset ι).offDiag.card : ℝ) * (R * (Fintype.card Ω : ℝ)) := by
        linarith [h_offDiag_sum_bound]
    _ = (2 + ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) * R) * (Fintype.card Ω : ℝ) := by
        rw [h_offDiag_card]; ring

/-- **Generic Bonferroni count bound.** A family of events each of probability `≥ ρ`,
with pairwise intersection probability `≤ R`, satisfies `|ι|·ρ ≤ 2` provided the gap
`(|ι|-1)·R ≤ ρ` holds. This is the abstract form of DFKRS Claim 4.14 / Claim 4.11. -/
theorem DHK.eventProb_count_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty Ω]
    (A : ι → Ω → Prop) {ρ R : ℝ}
    (hlo : ∀ i, ρ ≤ Probability.eventProb (A i))
    (hpair : ∀ i j, i ≠ j → Probability.eventProb (fun ω => A i ω ∧ A j ω) ≤ R)
    (hgap : ((Fintype.card ι : ℝ) - 1) * R ≤ ρ) :
    (Fintype.card ι : ℝ) * ρ ≤ 2 := by
  have hsum_lo : (Fintype.card ι : ℝ) * ρ ≤ ∑ i, Probability.eventProb (A i) := by
    rw [show (Fintype.card ι : ℝ) * ρ = ∑ _i : ι, ρ by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
    exact Finset.sum_le_sum (fun i _ => hlo i)
  have hbon := DHK.eventProb_two_mul_sum_le A hpair
  have hcast : ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp [h]
    · rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one]
  have hprod : ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ) * R ≤
      (Fintype.card ι : ℝ) * ρ := by
    rw [hcast, mul_assoc]
    exact mul_le_mul_of_nonneg_left hgap (by positivity)
  linarith [hbon, hsum_lo, hprod]

/-- **Second-moment (Cauchy–Schwarz) inequality.** For an event `Err l m` over a product
`L × M`, the square of its probability is at most the probability that it holds at two
independent `M`-samples sharing the same `L`-sample:
`Pr_{(l,m)}[Err]² ≤ Pr_{(l,m,m')}[Err l m ∧ Err l m']`. This is the `√` step of DFKRS
Claim 4.8 (single-plane error bounded by the square root of the two-plane agreement). -/
theorem DHK.eventProb_sq_le_pair {L M : Type*} [Fintype L] [Fintype M]
    [Nonempty L] [Nonempty M] (Err : L → M → Prop) :
    (Probability.eventProb (fun lm : L × M => Err lm.1 lm.2)) ^ 2 ≤
    Probability.eventProb (fun p : L × M × M => Err p.1 p.2.1 ∧ Err p.1 p.2.2) := by
  classical
  have hL : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos
  have hLHS : Probability.eventProb (fun lm : L × M => Err lm.1 lm.2) =
      (∑ l, ∑ m, (if Err l m then (1 : ℝ) else 0)) /
        ((Fintype.card L : ℝ) * (Fintype.card M : ℝ)) := by
    unfold Probability.eventProb Probability.avg
    rw [Fintype.card_prod]
    push_cast
    rw [Fintype.sum_prod_type]
  have hRHS : Probability.eventProb (fun p : L × M × M => Err p.1 p.2.1 ∧ Err p.1 p.2.2) =
      (∑ l, (∑ m, (if Err l m then (1 : ℝ) else 0)) ^ 2) /
        ((Fintype.card L : ℝ) * ((Fintype.card M : ℝ) * (Fintype.card M : ℝ))) := by
    unfold Probability.eventProb Probability.avg
    rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    refine Finset.sum_congr rfl ?_
    intro m' _
    by_cases h1 : Err l m <;> by_cases h2 : Err l m' <;> simp [h1, h2]
  rw [hLHS, hRHS, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
  have hcs : (∑ l, ∑ m, (if Err l m then (1 : ℝ) else 0)) ^ 2 ≤
      (Fintype.card L : ℝ) * ∑ l, (∑ m, (if Err l m then (1 : ℝ) else 0)) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset L))
      (f := fun l => ∑ m, (if Err l m then (1 : ℝ) else 0))
    rwa [Finset.card_univ] at this
  nlinarith [hcs, hL, hM]

/--
**Dependent-fiber square step of Claim 4.8.**  For a sampler that first chooses
a base `l` and then two independent samples from the fiber `M l`, the square of the
probability of the single-sample error event is at most the probability
that both independent fiber samples are erroneous.  This is the Cauchy–Schwarz step
for the paper's line-conditioned sampler, whose plane fibers depend on
the selected line.
-/
theorem DHK.eventProb_sigma_left_sq_le_dependent_pair
    {L : Type*} [Fintype L] [Nonempty L]
    {M : L → Type*} [∀ l, Fintype (M l)] [∀ l, Nonempty (M l)]
    (Err : ∀ l, M l → Prop) :
    (Probability.eventProb
      (fun sample : Σ l : L, M l × M l => Err sample.1 sample.2.1)) ^ 2 ≤
      Probability.eventProb
        (fun sample : Σ l : L, M l × M l =>
          Err sample.1 sample.2.1 ∧ Err sample.1 sample.2.2) := by
  classical
  let a : L → ℝ := fun l => ∑ m : M l, (if Err l m then (1 : ℝ) else 0)
  let n : L → ℝ := fun l => Fintype.card (M l)
  let total : ℝ := ∑ l : L, n l ^ (2 : ℕ)
  let Sample : Type _ := Σ l : L, M l × M l
  let LeftEvent : Sample → Prop := fun sample => Err sample.1 sample.2.1
  let PairEvent : Sample → Prop :=
    fun sample => Err sample.1 sample.2.1 ∧ Err sample.1 sample.2.2
  change (Probability.eventProb LeftEvent) ^ 2 ≤ Probability.eventProb PairEvent
  have htotal_card :
      (Fintype.card Sample : ℝ) = total := by
    rw [Fintype.card_sigma]
    simp [total, n, Fintype.card_prod, pow_two]
  have htotal_pos : 0 < total := by
    rw [← htotal_card]
    have hsample : Nonempty Sample := by
      rcases (inferInstance : Nonempty L) with ⟨l₀⟩
      rcases (inferInstance : Nonempty (M l₀)) with ⟨m₀⟩
      exact ⟨⟨l₀, (m₀, m₀)⟩⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr hsample :
      0 < Fintype.card Sample)
  have hnum_left :
      (∑ sample : Sample, (if LeftEvent sample then (1 : ℝ) else 0)) =
        ∑ l : L, a l * n l := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl ?_
    intro l _hl
    rw [Fintype.sum_prod_type]
    calc
      (∑ m : M l, ∑ _m' : M l, (if Err l m then (1 : ℝ) else 0))
          = ∑ m : M l, (if Err l m then (1 : ℝ) else 0) * n l := by
            refine Finset.sum_congr rfl ?_
            intro m _hm
            by_cases h : Err l m <;> simp [n, h]
      _ = a l * n l := by
            rw [Finset.sum_mul]
  have hnum_pair :
      (∑ sample : Sample, (if PairEvent sample then (1 : ℝ) else 0)) =
        ∑ l : L, a l ^ (2 : ℕ) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl ?_
    intro l _hl
    rw [Fintype.sum_prod_type]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _hm
    refine Finset.sum_congr rfl ?_
    intro m' _hm'
    by_cases hm : Err l m <;> by_cases hm' : Err l m' <;> simp [PairEvent, hm, hm']
  have hleft :
      Probability.eventProb LeftEvent =
        (∑ l : L, a l * n l) / total := by
    unfold Probability.eventProb Probability.avg
    change
      ((∑ sample : Sample, (if LeftEvent sample then (1 : ℝ) else 0)) /
        (Fintype.card Sample : ℝ)) =
        (∑ l : L, a l * n l) / total
    rw [hnum_left, htotal_card]
  have hpair :
      Probability.eventProb PairEvent =
        (∑ l : L, a l ^ (2 : ℕ)) / total := by
    unfold Probability.eventProb Probability.avg
    have hindicator :
        (∑ ω : Sample,
            @ite ℝ (PairEvent ω) (Classical.propDecidable (PairEvent ω)) 1 0) =
          ∑ sample : Sample, (if PairEvent sample then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro sample _hsample
      by_cases h : PairEvent sample <;> simp [h]
    rw [hindicator, hnum_pair, htotal_card]
  rw [hleft, hpair, div_pow]
  have hcs :
      (∑ l : L, a l * n l) ^ (2 : ℕ) ≤
        (∑ l : L, a l ^ (2 : ℕ)) * total := by
    have h :=
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset L)) a n
    simpa [total] using h
  rw [div_le_div_iff₀ (by positivity) htotal_pos]
  nlinarith [hcs, htotal_pos]

/-- **Statistical-distance event-shift bound** (DFKRS Claim 4.13, abstract form). For
two weight functions `p, q` on a finite sample space, the weights of any event differ by at
most `∑ω |p ω - q ω|`. This is how the `O(|F|⁻¹)`-almost-uniform conclusion of Claim 4.13 is
used: an event bound proved for the uniform plane distribution transfers, up to the
statistical distance, to the Subspace-vs-Point sampler distribution. -/
theorem DHK.abs_weightedSum_filter_sub_le {Ω : Type*} [Fintype Ω]
    (p q : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    |∑ ω ∈ Finset.univ.filter E, p ω - ∑ ω ∈ Finset.univ.filter E, q ω| ≤
    ∑ ω, |p ω - q ω| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro ω _ _
  exact abs_nonneg _

/-- **Polynomial identity from value equality** (Schwartz–Zippel corollary):
two degree-`r` LDFs over a finite field with `r < |F|` are equal as
polynomials iff they evaluate identically. -/
theorem LDF.eq_poly_of_eval_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d r : ℕ} (p q : LDF F d r) (hr : (r : ℝ) < Fintype.card F)
    (h : ∀ x : Fin d → F, p.eval x = q.eval x) : p.poly = q.poly := by
  by_contra hpq
  have : Nonempty (Fin d → F) := ⟨fun _ => 0⟩
  have h_event_true :
      (fun x : Fin d → F => p.eval x = q.eval x) = (fun _ => True) := by
    funext x; exact propext ⟨fun _ => trivial, fun _ => h x⟩
  have h_prob_one :
      Probability.eventProb (fun x : Fin d → F => p.eval x = q.eval x) = 1 := by
    rw [h_event_true]
    classical
    unfold Probability.eventProb Probability.avg
    simp [Finset.card_univ]
  have h_disagree := LDF.disagree_fraction (hpq : p.poly ≠ q.poly)
  rw [h_prob_one] at h_disagree
  have hr_div : (r : ℝ) / (Fintype.card F : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast Fintype.card_pos)]
    exact hr
  linarith

/-! ### Section 2: Domains

A `Domain` captures the variable space (dimension `d`), the polynomial-degree
windows (`s` for "good" assignments, `r` for "feasible" assignments), and the
finite parameter set `D ⊆ F^d` over which assignments are restricted. -/

/-- A domain in the sense of DFKRS Section 2: a triple `(d, s, r)` with `s ≤ r`, plus a
nonempty parameter set `D ⊆ F^d`, given as a `Finset`. The degrees `s` and `r` bound good and
feasible assignments respectively. -/
structure Domain (F : Type*) [CommSemiring F] [DecidableEq F] where
  /-- Dimension: number of variables. -/
  dim : ℕ
  /-- Lower degree window: the degree of a "good" (true) assignment. -/
  lowerDeg : ℕ
  /-- Upper degree window: the degree allowed in a "feasible" candidate. -/
  upperDeg : ℕ
  /-- The parameter set, a finite subset of `F^dim`. -/
  param : Finset (Fin dim → F)
  /-- Lower degree does not exceed upper degree. -/
  lower_le_upper : lowerDeg ≤ upperDeg
  /-- The parameter set is nonempty. -/
  param_nonempty : param.Nonempty

namespace Domain

variable [CommSemiring F] [DecidableEq F]

/-- An assignment of values to parameter-set points. -/
abbrev Assignment (D : Domain F) := (Fin D.dim → F) → F

/-- A *good* assignment: there exists an LDF of degree `≤ lowerDeg` matching
the assignment on every parameter point. -/
def IsGoodAssignment (D : Domain F) (a : D.Assignment) : Prop :=
  ∃ p : LDF F D.dim D.lowerDeg, ∀ x ∈ D.param, p.eval x = a x

/-- A *feasible* assignment: there exists an LDF of degree `≤ upperDeg`
matching the assignment on every parameter point. -/
def IsFeasibleAssignment (D : Domain F) (a : D.Assignment) : Prop :=
  ∃ p : LDF F D.dim D.upperDeg, ∀ x ∈ D.param, p.eval x = a x

/-- The trivial degenerate domain: dim = lowerDeg = upperDeg = 0, parameter
set is the singleton `{Fin.elim0}`. -/
def trivial (F : Type*) [CommSemiring F] [DecidableEq F] : Domain F where
  dim := 0
  lowerDeg := 0
  upperDeg := 0
  param := {Fin.elim0}
  lower_le_upper := Nat.le_refl 0
  param_nonempty := ⟨Fin.elim0, Finset.mem_singleton.mpr rfl⟩

@[simp] theorem trivial_dim : (Domain.trivial F).dim = 0 := rfl
@[simp] theorem trivial_lowerDeg : (Domain.trivial F).lowerDeg = 0 := rfl
@[simp] theorem trivial_upperDeg : (Domain.trivial F).upperDeg = 0 := rfl

/-- A good assignment is feasible (just lift the degree). -/
theorem IsGoodAssignment.toFeasible (D : Domain F) {a : D.Assignment}
    (h : D.IsGoodAssignment a) : D.IsFeasibleAssignment a := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.ofLE D.lower_le_upper, ?_⟩
  intro x hx
  exact hp x hx

/-- The assignment defined by evaluating an LDF of lower-degree is good. -/
theorem IsGoodAssignment.of_ldf (D : Domain F) (p : LDF F D.dim D.lowerDeg) :
    D.IsGoodAssignment (fun x => p.eval x) :=
  ⟨p, fun _ _ => rfl⟩

/-- The assignment defined by evaluating an LDF of upper-degree is feasible. -/
theorem IsFeasibleAssignment.of_ldf (D : Domain F) (p : LDF F D.dim D.upperDeg) :
    D.IsFeasibleAssignment (fun x => p.eval x) :=
  ⟨p, fun _ _ => rfl⟩

end Domain

/-! ### Section 2: ρ-permissible LDFs

A candidate `r`-degree LDF is `ρ`-permissible at an assignment if it matches
the assignment on at least a `ρ`-fraction of the parameter set. -/

namespace Domain

variable [CommSemiring F] [DecidableEq F]

/-- The matching fraction: how many points of `param` does the candidate LDF
agree with the assignment on, normalized by `|param|`. -/
def matchingFraction (D : Domain F) (a : D.Assignment) (p : LDF F D.dim D.upperDeg) : ℝ :=
  ((D.param.filter (fun x => p.eval x = a x)).card : ℝ) / (D.param.card : ℝ)

/-- `ρ`-permissibility: the candidate LDF matches the assignment on at least
`ρ`-fraction of the parameter set. -/
def IsPermissible (D : Domain F) (ρ : ℝ) (a : D.Assignment) (p : LDF F D.dim D.upperDeg) : Prop :=
  ρ ≤ D.matchingFraction a p

/-! ### Basic range / monotonicity of `matchingFraction` and `IsPermissible` -/

/-- `matchingFraction` is always nonnegative. -/
theorem matchingFraction_nonneg (D : Domain F) (a : D.Assignment)
    (p : LDF F D.dim D.upperDeg) : 0 ≤ D.matchingFraction a p := by
  classical
  unfold matchingFraction
  positivity

/-- `matchingFraction` is always at most `1`. -/
theorem matchingFraction_le_one (D : Domain F) (a : D.Assignment)
    (p : LDF F D.dim D.upperDeg) : D.matchingFraction a p ≤ 1 := by
  classical
  unfold matchingFraction
  have h_card_pos : 0 < D.param.card := Finset.card_pos.mpr D.param_nonempty
  have h_filter_le : (D.param.filter (fun x => p.eval x = a x)).card ≤ D.param.card :=
    Finset.card_filter_le _ _
  rw [div_le_one (by exact_mod_cast h_card_pos)]
  exact_mod_cast h_filter_le

/-- `IsPermissible` is antitone in `ρ`: if `ρ' ≤ ρ` and `p` is `ρ`-permissible
then `p` is `ρ'`-permissible. -/
theorem IsPermissible.mono {D : Domain F} {ρ ρ' : ℝ} {a : D.Assignment}
    {p : LDF F D.dim D.upperDeg} (h : ρ' ≤ ρ) (hp : D.IsPermissible ρ a p) :
    D.IsPermissible ρ' a p :=
  le_trans h hp

/-- Any LDF is `0`-permissible (the trivial bound). -/
theorem IsPermissible_zero (D : Domain F) (a : D.Assignment)
    (p : LDF F D.dim D.upperDeg) : D.IsPermissible 0 a p :=
  matchingFraction_nonneg D a p

/-- No LDF is `ρ`-permissible for `ρ > 1` (the trivial impossibility). -/
theorem not_IsPermissible_of_gt_one {D : Domain F} {ρ : ℝ} {a : D.Assignment}
    {p : LDF F D.dim D.upperDeg} (h : 1 < ρ) : ¬ D.IsPermissible ρ a p := by
  intro hp
  exact absurd (le_trans hp (matchingFraction_le_one D a p)) (not_le.mpr h)

end Domain

/-! ### Section 2: LDF-readers

An `(ρ, ε)`-LDF-reader is a probabilistic procedure that, on input a domain
`D`, a randomness `R`, and a query point `x ∈ F^d`, outputs a candidate value
in `F`. Soundness `(ρ, ε)` says that the fraction of random strings on which
the reader is `ρ`-erroneous (disagrees with every `ρ`-permissible LDF on the parameter set)
is at most `ε`.

We model the reader as a function `Rand → (Fin D.dim → F) → F` (`LDFReader`) and soundness as
the predicate `Reader_isSound`. The readers of DFKRS Section
4 (Subspace-vs-Point, Composition) are proved sound against this predicate. -/

namespace Domain

variable [CommSemiring F] [DecidableEq F]

/-- An LDF-reader: a function from randomness and a query point to an
`F`-valued answer. -/
structure LDFReader (D : Domain F) (Rand : Type*) where
  /-- The reader function: given random string `R` and query point `x`,
  produce a candidate value. -/
  read : Rand → (Fin D.dim → F) → F

end Domain

/-! ### Convenience: matching against a specific candidate LDF

We expose the predicate "at random string `R`, the reader's answer at every
parameter point equals the candidate LDF's value" as a Prop. This is
used to phrase soundness: a reader is `ρ`-erroneous at `R` if
its answers fail this match for every `ρ`-permissible LDF. -/

namespace Domain

variable [CommSemiring F] [DecidableEq F]

/-- The reader at random string `R` is "consistent with" the LDF `p` if at
every parameter point of `D`, the reader's answer at that point equals
`p`'s evaluation. -/
def Reader_consistentWith {D : Domain F} {Rand : Type*}
    (reader : D.LDFReader Rand) (R : Rand)
    (p : LDF F D.dim D.upperDeg) : Prop :=
  ∀ x ∈ D.param, reader.read R x = p.eval x

/-- The reader at random string `R` is `ρ`-erroneous wrt assignment `a` if
no `ρ`-permissible LDF is consistent with the reader's answers at `R`. -/
def Reader_isErroneous {D : Domain F} {Rand : Type*}
    (reader : D.LDFReader Rand) (R : Rand) (ρ : ℝ) (a : D.Assignment) : Prop :=
  ∀ p : LDF F D.dim D.upperDeg, D.IsPermissible ρ a p →
    ¬ Reader_consistentWith reader R p

end Domain

/-! ### `(ρ, ε)`-soundness

A reader satisfies `(ρ, ε)`-soundness if, for every assignment `a`, the
fraction of randomness for which it is `ρ`-erroneous is at most `ε`. -/

namespace Domain

variable [CommSemiring F] [DecidableEq F]

/-- The `(ρ, ε)`-soundness predicate on an LDF-reader: for every assignment `a`, the reader is
`ρ`-erroneous on at most an `ε` fraction of random strings.  The erroneous-at-`R` predicate is
decided classically, so no `DecidablePred` instance is needed. -/
def Reader_isSound {D : Domain F} {Rand : Type*} [Fintype Rand]
    (reader : D.LDFReader Rand) (ρ ε : ℝ) : Prop :=
  ∀ a : D.Assignment,
    (by classical
        exact ((((Finset.univ : Finset Rand).filter
          (fun R => D.Reader_isErroneous reader R ρ a)).card : ℝ) /
          (Fintype.card Rand : ℝ)) : ℝ) ≤ ε

/-! ### Monotonicity of soundness -/

/-- `Reader_isSound` is monotone in `ε`: enlarging the error bound preserves
soundness. -/
theorem Reader_isSound.mono_ε {D : Domain F} {Rand : Type*} [Fintype Rand]
    {reader : D.LDFReader Rand} {ρ ε ε' : ℝ}
    (h : D.Reader_isSound reader ρ ε) (hε : ε ≤ ε') :
    D.Reader_isSound reader ρ ε' :=
  fun a => le_trans (h a) hε

/-- If a reader is erroneous at threshold `ρ'`, it is also erroneous at any
larger threshold `ρ ≥ ρ'` (more LDFs are `ρ'`-permissible, so the universal
in `Reader_isErroneous` is stricter at the smaller threshold). -/
theorem Reader_isErroneous.mono_ρ {D : Domain F} {Rand : Type*}
    {reader : D.LDFReader Rand} {R : Rand} {ρ ρ' : ℝ} {a : D.Assignment}
    (hρ : ρ' ≤ ρ) (h : D.Reader_isErroneous reader R ρ' a) :
    D.Reader_isErroneous reader R ρ a := by
  intro p hp
  exact h p (IsPermissible.mono hρ hp)

/-- `Reader_isSound` strengthens at smaller `ρ`: lowering the permissibility
threshold (making more LDFs permissible) preserves soundness. -/
theorem Reader_isSound.mono_ρ {D : Domain F} {Rand : Type*} [Fintype Rand]
    {reader : D.LDFReader Rand} {ρ ρ' ε : ℝ}
    (h : D.Reader_isSound reader ρ ε) (hρ : ρ' ≤ ρ) :
    D.Reader_isSound reader ρ' ε := by
  intro a
  classical
  have h_subset :
      ((Finset.univ : Finset Rand).filter
        (fun R => D.Reader_isErroneous reader R ρ' a)) ⊆
      ((Finset.univ : Finset Rand).filter
        (fun R => D.Reader_isErroneous reader R ρ a)) := by
    intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
    exact Reader_isErroneous.mono_ρ hρ hR
  have h_card_le :
      ((((Finset.univ : Finset Rand).filter
        (fun R => D.Reader_isErroneous reader R ρ' a)).card : ℝ)) ≤
      ((((Finset.univ : Finset Rand).filter
        (fun R => D.Reader_isErroneous reader R ρ a)).card : ℝ) ) := by
    exact_mod_cast Finset.card_le_card h_subset
  have h_denom_nn : (0 : ℝ) ≤ (Fintype.card Rand : ℝ) := by exact_mod_cast Nat.zero_le _
  have h_ratio_le :
      ((((Finset.univ : Finset Rand).filter
        (fun R => D.Reader_isErroneous reader R ρ' a)).card : ℝ) /
        (Fintype.card Rand : ℝ)) ≤
      ((((Finset.univ : Finset Rand).filter
        (fun R => D.Reader_isErroneous reader R ρ a)).card : ℝ) /
        (Fintype.card Rand : ℝ)) :=
    div_le_div_of_nonneg_right h_card_le h_denom_nn
  exact le_trans h_ratio_le (h a)

/-- Any reader is trivially `(ρ, ε)`-sound when `1 ≤ ε`, since the erroneous
fraction is always at most `1`. -/
theorem Reader_isSound.of_one_le {D : Domain F} {Rand : Type*} [Fintype Rand]
    (reader : D.LDFReader Rand) {ρ ε : ℝ} (hε : 1 ≤ ε) :
    D.Reader_isSound reader ρ ε := by
  intro a
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card Rand) with hN | hN
  · rw [hN]; simp; linarith
  · have hN_pos : (0 : ℝ) < (Fintype.card Rand : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hN_pos]
    have h_card_le :
        (((Finset.univ : Finset Rand).filter
          (fun R => D.Reader_isErroneous reader R ρ a)).card : ℝ) ≤
        (Fintype.card Rand : ℝ) := by
      rw [← Finset.card_univ]; exact_mod_cast Finset.card_filter_le _ _
    calc (((Finset.univ : Finset Rand).filter
          (fun R => D.Reader_isErroneous reader R ρ a)).card : ℝ)
        ≤ (Fintype.card Rand : ℝ) := h_card_le
      _ ≤ ε * (Fintype.card Rand : ℝ) := by nlinarith [hN_pos]

/-- **DFKRS Proposition 4.18 (extension preserves soundness), abstract form.**
Let `reader_in` be a `(ρ, ε)`-sound LDF-reader on `D_in` and `reader_out` a reader
on `D_out`. If every output-erroneous random string is also input-erroneous,
under a correspondence `corr` mapping output assignments to input assignments,
then `reader_out` is `(ρ, ε)`-sound.

This is the core of Proposition 4.18: replacing the active domain by an
extension `e(G)` preserves the `(ρ, ε)` parameters. The hypothesis `h_transfer`
is what the extension's encoding and gluing maps provide: a permissible LDF
consistent with `reader_in` lifts to a permissible LDF consistent with
`reader_out`, so the output erroneous set is contained in the input one. -/
theorem reader_pullback_isSound
    {D_in D_out : Domain F} {Rand : Type*} [Fintype Rand]
    {reader_in : D_in.LDFReader Rand} {reader_out : D_out.LDFReader Rand} {ρ ε : ℝ}
    (h_in : D_in.Reader_isSound reader_in ρ ε)
    (corr : D_out.Assignment → D_in.Assignment)
    (h_transfer : ∀ (a_out : D_out.Assignment) (R : Rand),
        D_out.Reader_isErroneous reader_out R ρ a_out →
        D_in.Reader_isErroneous reader_in R ρ (corr a_out)) :
    D_out.Reader_isSound reader_out ρ ε := by
  intro a_out
  classical
  have h_subset :
      ((Finset.univ : Finset Rand).filter
        (fun R => D_out.Reader_isErroneous reader_out R ρ a_out)) ⊆
      ((Finset.univ : Finset Rand).filter
        (fun R => D_in.Reader_isErroneous reader_in R ρ (corr a_out))) := by
    intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
    exact h_transfer a_out R hR
  have h_card_le :
      (((Finset.univ : Finset Rand).filter
        (fun R => D_out.Reader_isErroneous reader_out R ρ a_out)).card : ℝ) ≤
      (((Finset.univ : Finset Rand).filter
        (fun R => D_in.Reader_isErroneous reader_in R ρ (corr a_out))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card h_subset
  have h_denom_nn : (0 : ℝ) ≤ (Fintype.card Rand : ℝ) := by exact_mod_cast Nat.zero_le _
  exact le_trans (div_le_div_of_nonneg_right h_card_le h_denom_nn) (h_in (corr a_out))

end Domain

end

end
end PCP.DFKRS
