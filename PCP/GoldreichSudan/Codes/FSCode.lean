import PCP.GoldreichSudan.Basic
import PCP.ALMSS.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finiteness

/-!
# Goldreich–Sudan §3.1: the basic code (FS-code)

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes §3.1, "The Basic Code (FS-Code)", of Goldreich–Sudan (GS): the
Friedl–Sudan code `𝒞 : P_{m,d} → Σ^{|L_m|}` that sends an `m`-variate polynomial of total degree
at most `d` to the list of its restrictions to all lines of `F^m`, each restriction recorded as
the `d + 1` coefficients of a univariate polynomial (so `Σ = F^{d+1}`), together with the
intersecting-lines codeword test of GS §3.1.

## Main definitions

* `Line`, `Line.eval`, `Line.through`: `L_m` and the parameterized line `ℓ_{a,b}`,
  and the line through a prescribed point.
* `polySpace`: `P_{m,d}`.
* `restrictToLine`: the univariate `q_{a,b}(z) = p(ℓ_{a,b}(z))`.
* `fsEncode`, `fsEncodeₗ`: the FS-code `𝒞`, and its `F`-linear-map form.
* `ExpLE`, `msgPoly`, `fsCode`: the message space (coefficient vectors) and the resulting
  `Code F k n` over the alphabet `F`.
* `symEval`: the value at `t` of the degree-`≤ d` polynomial recorded by a `Σ = F^{d+1}` symbol.
* `intersectingLinesTester`: the codeword test of GS §3.1.

## Main results

* `Line.card_eq`: `|L_m| = |F|^{2m}`.
* `restrictToLine_eval`: `q_{a,b}(t) = p(ℓ_{a,b}(t))`.
* `restrictToLine_natDegree_le`: "since the polynomial `p` has total degree `d`, so does the
  univariate polynomial `q_{a,b}`".
* `fsEncode_linear`, `fsCode_isLinearCode`: `F`-linearity of the FS-code.
* `card_expLE`: `P_{m,d}` has `binom(m+d, d)` coefficients.
* `eq_one`: GS's Eq. (1), `log|P_{m,d}| / log|Σ| = binom(m+d, m)/(d+1)`.
* `intersectingLinesTester_perfectCompleteness`: the codeword test accepts every codeword with
  probability one.

The soundness of `intersectingLinesTester` ("if the oracle is `ε`-far from the code then this
is detected with probability `Ω(ε)`") is Lemma 3.1 of §3.2, proved for the truncated code as
`PCP.GoldreichSudan.lemma3_1`.

## Implementation notes

* `P_{m,d}` is `MvPolynomial.restrictTotalDegree (Fin m) F d`, mathlib's submodule of
  polynomials of total degree `≤ d`, since GS use `P_{m,d}` as an `F`-vector space. GS write
  "total degree `d`" but mean `≤ d`, as the coefficient count `binom(m+d, d)` shows.
* `Line` is a structure holding the two points `a, b`, i.e. a parameterized line
  `ℓ_{a,b}(t) = a + t·b`, as in GS §3.1 (GS count `|L_m| = |F|^{2m}`, i.e. parameterizations, not
  point sets). `Line.eval_eq_lineMap` relates it to `PCP.ALMSS.lineMap`.
* The codeword test is a `LinearCodewordTester`: the check `q'(t') = q''(t'')` is a single
  homogeneous `F`-linear condition on the `2(d+1)` field elements read. Its soundness is stated
  separately with `LinearCodewordTester.RejectsFar`.
* Eq. (1) is stated as an identity of logarithms of cardinalities, because GS's
  `k = binom(m+d, m)/(d+1)` is in general not an integer. The `Code` `fsCode` uses the integer
  message length `|ExpLE m d| = binom(m+d, d)` of `F`-symbols, the length at which GS state
  `F`-linearity.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-! ### Lines over `F^m` -/

/-- **A (parameterized) line over `F^m`**: GS's `ℓ_{a,b}`, "defined by two
points `a, b ∈ F^m`", consisting of the `|F|` points `ℓ_{a,b}(t) = (a₁ + t b₁, …, a_m + t b_m)`.

`L_m`, the set of lines, is the type `Line F m` itself. -/
structure Line (F : Type*) (m : ℕ) where
  /-- The point `a`, i.e. `ℓ_{a,b}(0)`. -/
  base : Fin m → F
  /-- The direction `b`. -/
  dir : Fin m → F

namespace Line

variable {F : Type*} {m : ℕ}

/-- `L_m` is in bijection with the pairs `(a, b) ∈ F^m × F^m` that define its elements. -/
def equivProd : Line F m ≃ ((Fin m → F) × (Fin m → F)) where
  toFun ℓ := (ℓ.base, ℓ.dir)
  invFun ab := ⟨ab.1, ab.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype F] [DecidableEq F] : Fintype (Line F m) :=
  Fintype.ofEquiv ((Fin m → F) × (Fin m → F)) equivProd.symm

instance [Fintype F] [DecidableEq F] : DecidableEq (Line F m) := fun ℓ ℓ' =>
  decidable_of_iff (ℓ.base = ℓ'.base ∧ ℓ.dir = ℓ'.dir)
    ⟨fun h => by cases ℓ; cases ℓ'; simp_all, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

instance [Nonempty F] : Nonempty (Line F m) :=
  ⟨⟨fun _ => Classical.arbitrary F, fun _ => Classical.arbitrary F⟩⟩

/-- **`|L_m| = |F|^{2m}`**. -/
theorem card_eq (F : Type*) [Fintype F] [DecidableEq F] (m : ℕ) :
    Fintype.card (Line F m) = Fintype.card F ^ (2 * m) := by
  rw [Fintype.card_congr (equivProd (F := F) (m := m)), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, two_mul, pow_add]

variable [Field F]

/-- **The point `ℓ_{a,b}(t) = a + t·b`**. -/
def eval (ℓ : Line F m) (t : F) : Fin m → F := fun i => ℓ.base i + t * ℓ.dir i

/-- `Line.eval` is `PCP.ALMSS.lineMap`. -/
theorem eval_eq_lineMap (ℓ : Line F m) (t : F) :
    ℓ.eval t = PCP.ALMSS.lineMap ℓ.base ℓ.dir t := rfl

@[simp] theorem eval_zero (ℓ : Line F m) : ℓ.eval 0 = ℓ.base := by
  funext i; simp [eval]

/-- **The line through `r` with direction `h`, parameterized so that `ℓ(t) = r`**
(GS §3.1: "two random lines `ℓ'`, `ℓ''` going through `r`, i.e. `ℓ'(t') = r` …"). -/
def through (r h : Fin m → F) (t : F) : Line F m :=
  ⟨fun i => r i - t * h i, h⟩

@[simp] theorem through_eval (r h : Fin m → F) (t : F) : (through r h t).eval t = r := by
  funext i; simp [through, eval]

end Line

/-! ### `P_{m,d}` and the restriction of a polynomial to a line -/

variable {F : Type*} [Field F] {m d : ℕ}

/-- **`P_{m,d}`**: the `m`-variate polynomials over `F` of total degree at
most `d`. GS says "total degree `d`", but means `≤ d`: the representation is "the list of its
`binom(m+d, d)` coefficients", which counts *all* monomials of total degree `≤ d`. -/
abbrev polySpace (F : Type*) [Field F] (m d : ℕ) : Submodule F (MvPolynomial (Fin m) F) :=
  MvPolynomial.restrictTotalDegree (Fin m) F d

theorem mem_polySpace {p : MvPolynomial (Fin m) F} :
    p ∈ polySpace F m d ↔ p.totalDegree ≤ d :=
  MvPolynomial.mem_restrictTotalDegree _ _ _

/-- The affine substitution `zᵢ ↦ aᵢ + bᵢ·z` defining the restriction to `ℓ_{a,b}`. -/
def lineSubst (ℓ : Line F m) : Fin m → Polynomial F :=
  fun i => Polynomial.C (ℓ.base i) + Polynomial.C (ℓ.dir i) * Polynomial.X

theorem lineSubst_natDegree_le (ℓ : Line F m) (i : Fin m) :
    (lineSubst ℓ i).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  simp only [Polynomial.natDegree_C, max_le_iff]
  exact ⟨Nat.zero_le _, (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le⟩

/-- **The univariate restriction `q_{a,b}(z) = p(ℓ_{a,b}(z))`**. -/
def restrictToLine (ℓ : Line F m) (p : MvPolynomial (Fin m) F) : Polynomial F :=
  MvPolynomial.aeval (lineSubst ℓ) p

/-- **`q_{a,b}` is the restriction of `p` to the line**:
`q_{a,b}(t) = p(ℓ_{a,b}(t))`. -/
theorem restrictToLine_eval (ℓ : Line F m) (p : MvPolynomial (Fin m) F) (t : F) :
    (restrictToLine ℓ p).eval t = MvPolynomial.eval (ℓ.eval t) p := by
  have h := MvPolynomial.comp_aeval_apply (f := lineSubst ℓ) (Polynomial.aeval (R := F) t) p
  simp only [Polynomial.coe_aeval_eq_eval] at h
  have hfun : (fun i => Polynomial.eval t (lineSubst ℓ i)) = ℓ.eval t := by
    funext i
    simp only [lineSubst, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Line.eval]
    ring
  rw [restrictToLine, h, hfun, MvPolynomial.aeval_eq_eval]

/-! ### The degree bound of the restriction -/

/-- Substituting polynomials of degree at most one into `p` gives a univariate polynomial of
degree at most `p.totalDegree`. This is the univariate analogue of `PCP.aeval_totalDegree_le`. -/
theorem natDegree_aeval_le_totalDegree (σ : Fin m → Polynomial F)
    (hσ : ∀ i, (σ i).natDegree ≤ 1) (p : MvPolynomial (Fin m) F) :
    (MvPolynomial.aeval σ p).natDegree ≤ p.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun s hs => ?_)
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hC : ((algebraMap F (Polynomial F)) (p.coeff s)).natDegree = 0 := by
    simp [Polynomial.algebraMap_eq]
  rw [hC, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ s.support, ((σ i) ^ (s i)).natDegree
      ≤ ∑ i ∈ s.support, s i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (s i) (hσ i))
    _ ≤ p.totalDegree := Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hs

/-- **"Since the polynomial `p` has total degree `d`, so does the univariate polynomial
`q_{a,b}`"**. -/
theorem restrictToLine_natDegree_le (ℓ : Line F m) (p : MvPolynomial (Fin m) F) :
    (restrictToLine ℓ p).natDegree ≤ p.totalDegree :=
  natDegree_aeval_le_totalDegree _ (lineSubst_natDegree_le ℓ) p

theorem restrictToLine_natDegree_le_of_mem (ℓ : Line F m) {p : MvPolynomial (Fin m) F}
    (hp : p.totalDegree ≤ d) : (restrictToLine ℓ p).natDegree ≤ d :=
  (restrictToLine_natDegree_le ℓ p).trans hp

/-! ### The FS-code `𝒞` -/

/-- **The FS-code**: `𝒞(p)_ℓ` is the univariate polynomial `q_{a,b}`
recorded as its `d + 1` coefficients, i.e. as an element of `Σ = F^{d+1}`. -/
def fsEncode (d : ℕ) (p : MvPolynomial (Fin m) F) : Line F m → Sym F (d + 1) :=
  fun ℓ i => (restrictToLine ℓ p).coeff (i : ℕ)

/-- **The FS-code as an `F`-linear map** — the content of GS's "`F`-linearity" paragraph:
`𝒞(α'p' + α''p'')_ℓ = α'𝒞(p')_ℓ + α''𝒞(p'')_ℓ`, because
`(α'p' + α''p'')(ℓ(z)) = α'p'(ℓ(z)) + α''p''(ℓ(z))`. -/
def fsEncodeₗ (F : Type*) [Field F] (m d : ℕ) :
    MvPolynomial (Fin m) F →ₗ[F] (Line F m → Sym F (d + 1)) where
  toFun := fsEncode d
  map_add' p q := by
    funext ℓ i
    simp [fsEncode, restrictToLine]
  map_smul' a p := by
    funext ℓ i
    simp [fsEncode, restrictToLine]

@[simp] theorem fsEncodeₗ_apply (p : MvPolynomial (Fin m) F) :
    fsEncodeₗ F m d p = fsEncode d p := rfl

/-- **`F`-linearity of the FS-code**, in GS's own display: for every
`α', α'' ∈ F` and `p', p'' ∈ P_{m,d}`, `𝒞(α'p' + α''p'')_ℓ = α'𝒞(p')_ℓ + α''𝒞(p'')_ℓ`. -/
theorem fsEncode_linear (a b : F) (p q : MvPolynomial (Fin m) F) :
    fsEncode d (a • p + b • q) = a • fsEncode d p + b • fsEncode d q := by
  have := (fsEncodeₗ F m d).map_add (a • p) (b • q)
  simp only [fsEncodeₗ_apply, map_smul] at this
  simpa [fsEncodeₗ_apply] using this

/-- If `p` has total degree at most `d`, every coefficient of index above `d` of its restriction
to a line vanishes, so the `d + 1` coefficients of `𝒞(p)_ℓ` determine the restriction. -/
theorem restrictToLine_coeff_eq_zero (ℓ : Line F m) {p : MvPolynomial (Fin m) F}
    (hp : p.totalDegree ≤ d) {i : ℕ} (hi : d < i) : (restrictToLine ℓ p).coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (restrictToLine_natDegree_le_of_mem ℓ hp) hi)

/-! ### The message space and Eq. (1) -/

/-- Exponent vectors of total degree `≤ d` in `m` variables, i.e. the monomials indexing the
`binom(m+d, d)` coefficients of an element of `P_{m,d}`. Each exponent is stored in `Fin (d + 1)`,
which makes `ExpLE m d` a `Fintype`. -/
abbrev ExpLE (m d : ℕ) : Type := {e : Fin m → Fin (d + 1) // ∑ i, (e i : ℕ) ≤ d}

/-- The monomial (as a `Finsupp`) named by an exponent vector. -/
def ExpLE.toMono (e : ExpLE m d) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e.1 i : ℕ)

theorem ExpLE.toMono_sum (e : ExpLE m d) : (e.toMono.sum fun _ k => k) ≤ d := by
  rw [ExpLE.toMono, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simpa using e.2

/-- The total degree `∑ eᵢ` of an exponent vector, as an element of `Fin (d + 1)`. -/
def ExpLE.sumIndex (e : ExpLE m d) : Fin (d + 1) :=
  ⟨∑ i, (e.1 i : ℕ), by omega⟩

/-- The exponent vector of a finitely supported `f : Fin m →₀ ℕ` whose entries sum to `k ≤ d`. -/
def ExpLE.ofFinsuppAntidiag {m d : ℕ} (k : Fin (d + 1))
    (f : Fin m →₀ ℕ)
    (hf : f ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin m)) (k : ℕ)) : ExpLE m d :=
  ⟨fun i => ⟨f i, by
      have hsum := (Finset.mem_finsuppAntidiag'.mp hf).1
      have hle := Finsupp.single_eval_le_sum f (g := fun x : ℕ => x) rfl
        (fun _ => Nat.zero_le _) i
      rw [hsum] at hle
      omega⟩,
    by
      have hsum := (Finset.mem_finsuppAntidiag'.mp hf).1
      have hle : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.isLt
      calc
        ∑ i : Fin m, ((⟨f i, by
          have hle' := Finsupp.single_eval_le_sum f (g := fun x : ℕ => x) rfl
            (fun _ => Nat.zero_le _) i
          rw [hsum] at hle'
          omega⟩ : Fin (d + 1)) : ℕ) = ∑ i : Fin m, f i := by simp
        _ = f.sum (fun _ x => x) := by
          symm
          exact Finsupp.sum_fintype f (fun _ x => x) (fun _ => rfl)
        _ = k := hsum
        _ ≤ d := hle⟩

/-- Exponent vectors of total degree at most `d` correspond to pairs `(k, f)` with `k ≤ d` and `f`
in the antidiagonal of total `k`. -/
def ExpLE.antidiagEquiv {m d : ℕ} :
    ExpLE m d ≃ Sigma fun k : Fin (d + 1) =>
      (Finset.finsuppAntidiag (Finset.univ : Finset (Fin m)) (k : ℕ)) where
  toFun e :=
    ⟨e.sumIndex, ⟨e.toMono, by
      rw [Finset.mem_finsuppAntidiag']
      constructor
      · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [ExpLE.toMono, ExpLE.sumIndex]
      · exact Finset.subset_univ _⟩⟩
  invFun z := ExpLE.ofFinsuppAntidiag z.1 z.2.1 z.2.2
  left_inv e := by
    apply Subtype.ext
    funext i
    simp [ExpLE.ofFinsuppAntidiag, ExpLE.toMono]
  right_inv := by
    rintro ⟨k, ⟨f, hf⟩⟩
    have hsum := (Finset.mem_finsuppAntidiag'.mp hf).1
    have hsum' : ∑ i : Fin m, f i = (k : ℕ) := by
      calc
        ∑ i : Fin m, f i = f.sum (fun _ x => x) := by
          symm
          exact Finsupp.sum_fintype f (fun _ x => x) (fun _ => rfl)
        _ = k := hsum
    have hk : (ExpLE.ofFinsuppAntidiag k f hf).sumIndex = k := by
      apply Fin.ext
      simp [ExpLE.sumIndex, ExpLE.ofFinsuppAntidiag, hsum']
    apply Sigma.ext hk
    let b : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin m))
        ((ExpLE.ofFinsuppAntidiag k f hf).sumIndex : ℕ)) :=
      ⟨(ExpLE.ofFinsuppAntidiag k f hf).toMono, by
        rw [Finset.mem_finsuppAntidiag']
        constructor
        · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp [ExpLE.toMono, ExpLE.sumIndex]
        · exact Finset.subset_univ _⟩
    let c : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin m)) (k : ℕ)) :=
      ⟨f, hf⟩
    change HEq b c
    apply (Subtype.heq_iff_coe_eq (fun x => by simp [hk])).2
    apply Finsupp.ext
    intro i
    simp [b, c, ExpLE.ofFinsuppAntidiag, ExpLE.toMono]

/-- The polynomial with the prescribed coefficient vector: GS's "we represent each `p ∈ P_{m,d}`
by the list of its `binom(m+d, d)` coefficients", read backwards. -/
def msgPoly (d : ℕ) (c : ExpLE m d → F) : MvPolynomial (Fin m) F :=
  ∑ e : ExpLE m d, MvPolynomial.monomial e.toMono (c e)

theorem msgPoly_totalDegree_le (c : ExpLE m d → F) : (msgPoly d c).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le (fun e _ => ?_)
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans e.toMono_sum

theorem msgPoly_mem_polySpace (c : ExpLE m d → F) : msgPoly d c ∈ polySpace F m d :=
  mem_polySpace.mpr (msgPoly_totalDegree_le c)

theorem msgPoly_linear (a b : F) (c c' : ExpLE m d → F) :
    msgPoly d (a • c + b • c') = a • msgPoly d c + b • msgPoly d c' := by
  simp only [msgPoly, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp [MvPolynomial.smul_monomial, map_add]

/-- Stars-and-bars with the final coordinate recording the unused degree:
an exponent vector of total degree at most `d` is an `(m + 1)`-tuple whose
entries sum to `d`. -/
def expLEEquivNatSum (m d : ℕ) :
    ExpLE m d ≃ {P : Fin (m + 1) → ℕ // ∑ i, P i = d} :=
  { toFun := fun e =>
      ⟨Fin.cons (d - ∑ i, (e.1 i : ℕ)) (fun i => (e.1 i : ℕ)), by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact Nat.sub_add_cancel e.2⟩
    invFun := fun P =>
      ⟨fun i => ⟨P.1 i.succ, by
          have hi : P.1 i.succ ≤ ∑ j, P.1 j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.succ)
          rw [P.2] at hi
          omega⟩, by
        change (∑ i : Fin m, P.1 i.succ) ≤ d
        have hsum := P.2
        rw [Fin.sum_univ_succ] at hsum
        omega⟩
    left_inv := by
      intro e
      apply Subtype.ext
      funext i
      rfl
    right_inv := by
      intro P
      apply Subtype.ext
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · change d - ∑ i : Fin m, P.1 i.succ = P.1 0
        have hsum := P.2
        rw [Fin.sum_univ_succ] at hsum
        omega
      · rfl }

/-- The exponent vector of a monomial `v : Fin m →₀ ℕ` of total degree at most `d`. -/
def ExpLE.ofFinsupp (v : Fin m →₀ ℕ)
    (hv : v.sum (fun _ x => x) ≤ d) : ExpLE m d :=
  let e : Fin m → Fin (d + 1) := fun i => ⟨v i, by
    have hsum : v.sum (fun _ x => x) = ∑ j : Fin m, v j :=
      Finsupp.sum_fintype v (fun _ x => x) (fun _ => rfl)
    have hsum_le : (∑ j : Fin m, v j) ≤ d := by
      rw [← hsum]
      exact hv
    have hle := Finsupp.single_eval_le_sum v (g := fun x : ℕ => x) rfl
      (fun _ => Nat.zero_le _) i
    rw [hsum] at hle
    omega⟩
  ⟨e, by
    dsimp [e]
    calc
      ∑ i : Fin m, ((⟨v i, by
        have hsum : v.sum (fun _ x => x) = ∑ j : Fin m, v j :=
          Finsupp.sum_fintype v (fun _ x => x) (fun _ => rfl)
        have hsum_le : (∑ j : Fin m, v j) ≤ d := by
          rw [← hsum]
          exact hv
        have hle := Finsupp.single_eval_le_sum v (g := fun x : ℕ => x) rfl
          (fun _ => Nat.zero_le _) i
        rw [hsum] at hle
        omega⟩ : Fin (d + 1)) : ℕ) = ∑ i : Fin m, v i := by simp
      _ = v.sum (fun _ x => x) := by
        symm
        exact Finsupp.sum_fintype v (fun _ x => x) (fun _ => rfl)
      _ ≤ d := hv⟩

theorem ExpLE.toMono_ofFinsupp (v : Fin m →₀ ℕ)
    (hv : v.sum (fun _ x => x) ≤ d) :
    (ExpLE.ofFinsupp v hv).toMono = v := by
  apply Finsupp.ext
  intro i
  simp [ExpLE.ofFinsupp, ExpLE.toMono]

theorem ExpLE.toMono_injective :
    Function.Injective (ExpLE.toMono (m := m) (d := d)) := by
  intro e f h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi : e.toMono i = f.toMono i := congrArg (fun g => g i) h
  simpa [ExpLE.toMono] using hi

theorem msgPoly_coeff (c : ExpLE m d → F) (e : ExpLE m d) :
    (msgPoly d c).coeff e.toMono = c e := by
  rw [msgPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b hb hne
    simp [ExpLE.toMono_injective.ne hne, (ExpLE.toMono_injective.ne hne).symm]
  · simp

/-- The bijection between `P_{m,d}` and coefficient vectors `ExpLE m d → F`. -/
def polySpaceCoeffEquiv : polySpace F m d ≃ (ExpLE m d → F) where
  toFun p := fun e => p.1.coeff e.toMono
  invFun c := ⟨msgPoly d c, msgPoly_mem_polySpace c⟩
  left_inv p := by
    apply Subtype.ext
    apply MvPolynomial.ext
    intro v
    have hpdeg : p.1.totalDegree ≤ d := mem_polySpace.mp p.2
    by_cases hv : v.sum (fun _ x => x) ≤ d
    · let e : ExpLE m d := ExpLE.ofFinsupp v hv
      have he : e.toMono = v := ExpLE.toMono_ofFinsupp v hv
      rw [← he]
      exact msgPoly_coeff (fun e => p.1.coeff e.toMono) e
    · have hpv : p.1.coeff v = 0 := by
        by_contra hne
        have hmem : v ∈ p.1.support := (MvPolynomial.mem_support_iff).2 hne
        have hvle := MvPolynomial.le_totalDegree hmem
        exact hv (hvle.trans hpdeg)
      simp only [msgPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [hpv]
      apply Finset.sum_eq_zero
      intro e he
      by_cases hev : e.toMono = v
      · have hcontra : v.sum (fun _ x => x) ≤ d := by
          rw [← hev]
          exact e.toMono_sum
        exact (hv hcontra).elim
      · simp [hev, Ne.symm hev]
  right_inv c := by
    funext e
    exact msgPoly_coeff c e

/-- The number of coefficients of an element of `P_{m,d}` is `binom(m+d, d)`. The proof splits
the exponent vectors by total degree `j ≤ d` (`ExpLE.antidiagEquiv`) and sums
`multichoose m j` over `j ≤ d`. -/
theorem card_expLE (m d : ℕ) : Fintype.card (ExpLE m d) = Nat.choose (m + d) d := by
  classical
  calc
    Fintype.card (ExpLE m d) =
        Fintype.card (Sigma fun k : Fin (d + 1) =>
          (Finset.finsuppAntidiag (Finset.univ : Finset (Fin m)) (k : ℕ))) := by
      exact Fintype.card_congr ExpLE.antidiagEquiv
    _ = ∑ k : Fin (d + 1),
        Fintype.card (Finset.finsuppAntidiag (Finset.univ : Finset (Fin m)) (k : ℕ)) := by
      rw [Fintype.card_sigma]
    _ = ∑ k : Fin (d + 1), m.multichoose (k : ℕ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose]
      simp
    _ = ∑ i ∈ Finset.range (d + 1), m.multichoose i := by
      exact Fin.sum_univ_eq_sum_range (fun i => m.multichoose i) (d + 1)
    _ = Nat.choose (m + d) d := by
      rw [Nat.sum_range_multichoose]
      simpa [Nat.add_comm] using
        (Nat.choose_symm_of_eq_add (n := m + d) (a := m) (b := d) rfl)

/-- The bounded exponent vectors are exactly the finitely supported monomials
of total degree at most `d`. -/
def expLEEquivMonomial (m d : ℕ) :
    ExpLE m d ≃
      {s : Fin m →₀ ℕ // s.sum (fun _ e => e) ≤ d} :=
  { toFun := fun e => ⟨e.toMono, e.toMono_sum⟩
    invFun := fun s =>
      ⟨fun i => ⟨s.1 i, by
          have hi : s.1 i ≤ s.1.sum (fun _ e => e) := by
            rw [Finsupp.sum_fintype]
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            · intro j
              rfl
          omega⟩, by
        rw [← Finsupp.sum_fintype s.1 (fun _ e => e)]
        · exact s.2
        · intro i
          rfl⟩
    left_inv := by
      intro e
      apply Subtype.ext
      funext i
      simp [ExpLE.toMono]
    right_inv := by
      intro s
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      simp [ExpLE.toMono] }
/-- Bounded exponent vectors correspond to monomials of total degree at most `d`, via
`ExpLE.toMono`. -/
noncomputable def ExpLE.equivMonomialIndex (m d : ℕ) :
    ExpLE m d ≃ {s : Fin m →₀ ℕ // s.sum (fun _ k => k) ≤ d} where
  toFun e := ⟨e.toMono, e.toMono_sum⟩
  invFun s :=
    ⟨fun i => ⟨s.1 i, Nat.lt_succ_iff.mpr (by
      have hs : (∑ j, s.1 j) ≤ d := by
        simpa [Finsupp.sum_fintype] using s.2
      exact (Finset.single_le_sum (fun j _ => Nat.zero_le (s.1 j))
        (Finset.mem_univ i)).trans hs)⟩, by
      simpa [Finsupp.sum_fintype] using s.2⟩
  left_inv e := by
    apply Subtype.ext
    funext i
    rfl
  right_inv s := by
    apply Subtype.ext
    ext i
    rfl

/-- `|P_{m,d}| = |F|^{#coefficients}`, from the coefficient bijection `polySpaceCoeffEquiv`. -/
theorem card_polySpace_eq_pow (F : Type*) [Field F] [Fintype F] (m d : ℕ) :
    Nat.card (polySpace F m d) = Fintype.card F ^ Fintype.card (ExpLE m d) := by
  classical
  calc
    Nat.card (polySpace F m d) = Nat.card (ExpLE m d → F) :=
      Nat.card_congr polySpaceCoeffEquiv
    _ = Fintype.card (ExpLE m d → F) := Nat.card_eq_fintype_card
    _ = Fintype.card F ^ Fintype.card (ExpLE m d) := Fintype.card_fun

theorem card_polySpace (F : Type*) [Field F] [Fintype F] (m d : ℕ) :
    Nat.card (polySpace F m d) = Fintype.card F ^ Nat.choose (m + d) d := by
  rw [card_polySpace_eq_pow, card_expLE]

/-- `|Σ| = |F|^{d+1}`. -/
theorem card_sym (F : Type*) [Fintype F] [DecidableEq F] (d : ℕ) :
    Fintype.card (Sym F (d + 1)) = Fintype.card F ^ (d + 1) := by
  simp [Sym]

/-- **Eq. (1)**:
`k = log|P_{m,d}| / log|Σ| = binom(m+d, d)·log|F| / ((d+1)·log|F|) = binom(m+d, m)/(d+1)`. -/
theorem eq_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ)
    (hF : 1 < Fintype.card F) :
    Real.log (Nat.card (polySpace F m d)) / Real.log (Fintype.card (Sym F (d + 1)))
      = (Nat.choose (m + d) m : ℝ) / (d + 1) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hF
  have hlog : Real.log (Fintype.card F) ≠ 0 := ne_of_gt (Real.log_pos hq)
  have hsymm : Nat.choose (m + d) d = Nat.choose (m + d) m := by
    have : m + d - d = m := by omega
    rw [← Nat.choose_symm (Nat.le_add_left d m), this]
  rw [card_polySpace, card_sym]
  push_cast
  rw [Real.log_pow, Real.log_pow, hsymm]
  rw [mul_comm ((Nat.choose (m + d) m : ℕ) : ℝ), mul_comm ((d + 1 : ℕ) : ℝ)]
  rw [mul_div_mul_left _ _ hlog]
  push_cast
  ring

/-! ### The FS-code as a `Code` over the alphabet `F`, and its `F`-linearity -/

variable [Fintype F] [DecidableEq F]

/-- The block length of the FS-code measured in `F`-elements: `|L_m|` symbols of `Σ = F^{d+1}`. -/
abbrev fsCodeIndex (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) : Type _ :=
  Line F m × Fin (d + 1)

/-- **The FS-code as a `Code`**, over the alphabet `F`: messages are the
`binom(m+d, d)` coefficients of `p ∈ P_{m,d}`, and codewords are the `|L_m|·(d+1)` field
elements of the sequence `𝒞(p)`. This is exactly the granularity at which GS states
`F`-linearity — "the individual `F`-elements in the codeword sequence are linear combinations
(over `F`) of the `F`-elements in the information being encoded". -/
def fsCode (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) :
    Code F (Fintype.card (ExpLE m d)) (Fintype.card (fsCodeIndex F m d)) where
  encode c := fun j =>
    fsEncode d (msgPoly d fun e => c (Fintype.equivFin (ExpLE m d) e))
      ((Fintype.equivFin (fsCodeIndex F m d)).symm j).1
      ((Fintype.equivFin (fsCodeIndex F m d)).symm j).2

/-- **`F`-linearity of the FS-code**, in the `IsLinearCode` form. -/
theorem fsCode_isLinearCode : IsLinearCode (fsCode F m d) := by
  intro a b p q
  funext j
  have hc : (fun e => a * p (Fintype.equivFin (ExpLE m d) e)
        + b * q (Fintype.equivFin (ExpLE m d) e))
      = a • (fun e => p (Fintype.equivFin (ExpLE m d) e))
        + b • (fun e => q (Fintype.equivFin (ExpLE m d) e)) := by
    funext e; simp
  simp only [fsCode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc, msgPoly_linear, fsEncode_linear]
  simp

/-! ### The codeword test -/

/-- The value at `t` of the degree-`≤ d` univariate polynomial recorded by a `Σ = F^{d+1}`
symbol: `a(t) = ∑_{i ≤ d} aᵢ tⁱ`. -/
def symEval (a : Sym F (d + 1)) (t : F) : F := ∑ i : Fin (d + 1), a i * t ^ (i : ℕ)

omit [Fintype F] [DecidableEq F] in
/-- The symbol `𝒞(p)_ℓ` evaluates, as a univariate polynomial, to `p` on the line. -/
theorem symEval_fsEncode {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d)
    (ℓ : Line F m) (t : F) :
    symEval (fsEncode d p ℓ) t = MvPolynomial.eval (ℓ.eval t) p := by
  have hdeg : (restrictToLine ℓ p).natDegree < d + 1 :=
    Nat.lt_succ_of_le (restrictToLine_natDegree_le_of_mem ℓ hp)
  rw [← restrictToLine_eval ℓ p t, Polynomial.eval_eq_sum_range' hdeg, symEval]
  exact Fin.sum_univ_eq_sum_range (fun i => (restrictToLine ℓ p).coeff i * t ^ i) (d + 1)

/-- An enumeration `Line F m ≃ Fin |L_m|` of the lines, used to index FS-codewords as words for
a `LinearCodewordTester`. -/
def lineIdx (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    Line F m ≃ Fin (Fintype.card (Line F m)) :=
  Fintype.equivFin _

/-- `𝒞(p)`, indexed by `Fin |L_m|`. -/
def fsWord (d : ℕ) (p : MvPolynomial (Fin m) F) :
    Fin (Fintype.card (Line F m)) → Sym F (d + 1) :=
  fun j => fsEncode d p ((lineIdx F m).symm j)

@[simp] theorem fsWord_apply (d : ℕ) (p : MvPolynomial (Fin m) F) (ℓ : Line F m) :
    fsWord d p (lineIdx F m ℓ) = fsEncode d p ℓ := by
  simp [fsWord]

/-- The set of FS-codewords. -/
def fsCodewords (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) :
    Set (Fin (Fintype.card (Line F m)) → Sym F (d + 1)) :=
  {w | ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ d ∧ w = fsWord d p}

/-- The randomness of the intersecting-lines codeword test: a point
`r ∈ F^m`, two directions `h', h''`, and the two parameters `t', t''` at which the two lines
`ℓ' = through r h' t'` and `ℓ'' = through r h'' t''` hit `r`. -/
abbrev IntersectingRand (F : Type*) (m : ℕ) : Type _ :=
  ((Fin m → F) × (Fin m → F) × (Fin m → F)) × F × F

namespace IntersectingRand

variable {F : Type*} [Field F] {m : ℕ}

/-- The shared random point `r`. -/
def point (R : IntersectingRand F m) : Fin m → F := R.1.1

/-- The first random line through `r`. -/
def line₁ (R : IntersectingRand F m) : Line F m := Line.through R.1.1 R.1.2.1 R.2.1

/-- The second random line through `r`. -/
def line₂ (R : IntersectingRand F m) : Line F m := Line.through R.1.1 R.1.2.2 R.2.2

@[simp] theorem line₁_eval (R : IntersectingRand F m) : (line₁ R).eval R.2.1 = R.point :=
  Line.through_eval _ _ _

@[simp] theorem line₂_eval (R : IntersectingRand F m) : (line₂ R).eval R.2.2 = R.point :=
  Line.through_eval _ _ _

end IntersectingRand

/-- The single homogeneous linear condition `q'(t') − q''(t'') = 0` checked by the codeword test,
as a row vector on the `2(d+1)` field elements read. -/
def intersectRow (d : ℕ) (R : IntersectingRand F m) (i : Fin (2 * (d + 1))) : F :=
  if (finProdFinEquiv.symm i).1 = 0
    then R.2.1 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    else -(R.2.2 ^ ((finProdFinEquiv.symm i).2 : ℕ))

/-- **The codeword test**: select a random point `r ∈ F^m` and two random lines `ℓ'`, `ℓ''`
through `r`, read the two answer polynomials `q' = w_{ℓ'}`, `q'' = w_{ℓ''}`, and accept iff
`q'(t') = q''(t'')`.

The check is a single homogeneous `F`-linear condition on the `2(d+1)` coefficients read. GS
prove its soundness (Lemma 3.1 of §3.2) for the randomly truncated code; see
`PCP.GoldreichSudan.lemma3_1`. -/
def intersectingLinesTester (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) :
    LinearCodewordTester F (Fintype.card (Line F m)) (d + 1) 2 (IntersectingRand F m) where
  query R := ![lineIdx F m (IntersectingRand.line₁ R), lineIdx F m (IntersectingRand.line₂ R)]
  cond R := ⟨Matrix.of fun row i => if row = 0 then intersectRow d R i else 0⟩

/-- The value the codeword test reads off the symbol assigned to `ℓ`, for a codeword
`𝒞(p)`: it is `p(ℓ(t))`. -/
theorem sum_fsWord_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
    {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) (ℓ : Line F m) (t : F) :
    ∑ i : Fin (d + 1), t ^ (i : ℕ) * fsWord d p (lineIdx F m ℓ) i
      = MvPolynomial.eval (ℓ.eval t) p := by
  rw [← symEval_fsEncode hp ℓ t, symEval, fsWord_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- **Perfect completeness of the codeword test** (and GS's completeness
requirement in §2.1): for a codeword `𝒞(p)`, the two answer polynomials both
evaluate to `p(r)` at the shared point `r`, so the test accepts on every random string. -/
theorem intersectingLinesTester_perfectCompleteness
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) :
    (intersectingLinesTester F m d).PerfectCompleteness (fsCodewords F m d) := by
  rintro w ⟨p, hp, rfl⟩ R
  show (Matrix.of fun row i => if row = 0 then intersectRow d R i else 0).mulVec _ = 0
  funext row
  by_cases hrow : row = 0
  · subst hrow
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
    simp only [intersectRow, intersectingLinesTester, LinearCodewordTester.view,
      Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true,
      one_ne_zero, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
      Finset.sum_neg_distrib]
    rw [sum_fsWord_eq F hp (IntersectingRand.line₁ R) R.2.1,
      sum_fsWord_eq F hp (IntersectingRand.line₂ R) R.2.2]
    simp
  · simp [Matrix.mulVec, dotProduct, hrow]

end

end
end PCP.GoldreichSudan
