import PCP.Polynomial.Arithmetization
import PCP.MRLowDegree.Degree.LinearSubstitution
import PCP.ABSSW.VanishingCertificate
import PCP.HarshaSudan.GapPCS.PolynomialEvolution

/-!
# Arora–Safra Theorem 3.5, §4.2.1: the algebraic view of 3SAT

Arora–Sudan's Lemma 31 (= TR00-061's Lemma 5) recapitulates, in its §B.2, the properties of the
circuit verifier `V₂` of Arora–Safra [6, Proof of Theorem 3.5], without proving them.  This file
formalizes Arora–Safra's **Lemma 4.2.1.1**, the algebraic characterisation of satisfying
assignments that both halves of `V₂` rest on.

## What Lemma 4.2.1.1 says

Write `χⱼ(c, v) = 1` when `v` is the `j`-th variable of clause `c` and `0` otherwise, and
`sⱼ(c) = 1` when that occurrence is unnegated and `0` when it is negated.  Then an assignment `A`
satisfies the formula iff, for every clause `c` and *every* triple of variables `v₁, v₂, v₃`,

> `∏_{j=1}^{3} χⱼ(c, vⱼ) · (sⱼ(c) − A(vⱼ)) = 0`   (equation (14))

The two directions are the two facts the verifier needs:

* the *off-diagonal* triples contribute nothing, because some `χⱼ` vanishes — this is why the
  identity may be quantified over all of `[0,h]^{4m}` rather than over the actual clause
  structure, which is what makes it arithmetizable at all;
* on the *diagonal* triple the product is `∏ⱼ (sⱼ(c) − A(vⱼ))`, which vanishes exactly when some
  literal is satisfied, since a product in a field is zero iff some factor is.

Note that `sⱼ(c) − A(vⱼ) = 0` says precisely "literal `j` of clause `c` is true": for an
unnegated occurrence (`sⱼ = 1`) that is `A = 1`, and for a negated one (`sⱼ = 0`) it is `A = 0`.

## Scope

This is the combinatorial core, stated over an arbitrary field and arbitrary finite index types,
so it is independent of the grid encoding.  Arora–Safra's step from (14) to
(15) — replacing `χⱼ`, `sⱼ`, `A` by their degree-`h` polynomial extensions — is exactly the
"extension agrees with the function on the cube" property, available as
`PCP.eval_lowDegreeExtensionOfAssignment` (in `PCP.Polynomial.Arithmetization`); and the bound
`deg g_A ≤ 6h` is `algebraicClausePoly_totalDegree_le` below.

The verifier `V₂` is constructed in `PCP.HarshaSudan.AroraSafra.CircuitVerifier`; this file
supplies its algebraic core. Its construction also uses:

* the "`g_A` vanishes on the grid" check.  This does **not** go through Arora–Safra's
  zero-tester family (Lemma 4.2.1.2), whose error is a constant `1/8` — too large for the
  `poly(m,d,log|𝒞|)/|F|` of `V₂`'s soundness property.  Arora–Sudan say as much in their note
  after that property ("the analysis in [6] just applies the Schwartz–Zippel lemma a polynomial
  number of times … each application leads to an error of `poly(m,d)/|F|`"), and their restricted
  soundness clause — only for an `f_{p+1}` of degree `d` — is what permits the vanishing-certificate
  approach instead.  `PCP.ABSSW.exists_zeroGridVanishingCertificate`
  ("Corollary 2.10" of ABSSW, in `PCP.ABSSW.VanishingCertificate`) produces the same-degree
  certificate for any polynomial vanishing on a product grid, and
  `PCP.HarshaSudan.zeroAmplifyRule_vanishesOn_iff`
  (in `PCP.HarshaSudan.GapPCS.PolynomialEvolution`) is
  TR00-061's own version of the same idea;
* the projection structure `fᵢ = f_{p+1} ∘ ρᵢ` of `V₂`'s completeness property, represented by
  `BlockProjection` (below).
-/

namespace PCP.HarshaSudan
section
namespace AroraSafra

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] {ι κ : Type*}

/-- The literal `j` of clause `c` is true under `A`.  With `pol j c ∈ {0,1}` recording whether the
occurrence is unnegated, this is `A (var j c) = pol j c` — `1 = 1` for a true unnegated literal,
`0 = 0` for a true negated one. -/
def LiteralTrue (var : Fin 3 → κ → ι) (pol : Fin 3 → κ → F) (A : ι → F)
    (j : Fin 3) (c : κ) : Prop :=
  A (var j c) = pol j c

/-- The clause-`c` factor of equation (14), at an arbitrary variable triple. -/
def clauseProduct [DecidableEq ι] (var : Fin 3 → κ → ι) (pol : Fin 3 → κ → F) (A : ι → F)
    (c : κ) (v : Fin 3 → ι) : F :=
  ∏ j : Fin 3, (if v j = var j c then (1 : F) else 0) * (pol j c - A (v j))

/-- Off the diagonal the product vanishes: some `χⱼ` is zero.  This is what lets the identity be
quantified over *all* variable triples. -/
theorem clauseProduct_eq_zero_of_ne [DecidableEq ι] (var : Fin 3 → κ → ι) (pol : Fin 3 → κ → F)
    (A : ι → F) (c : κ) (v : Fin 3 → ι) (j : Fin 3) (hj : v j ≠ var j c) :
    clauseProduct var pol A c v = 0 := by
  classical
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp [hj]

/-- On the diagonal triple the indicators are all `1`, so the product is the literal product. -/
theorem clauseProduct_diag [DecidableEq ι] (var : Fin 3 → κ → ι) (pol : Fin 3 → κ → F)
    (A : ι → F) (c : κ) :
    clauseProduct var pol A c (fun j => var j c) = ∏ j : Fin 3, (pol j c - A (var j c)) := by
  classical
  unfold clauseProduct
  exact Finset.prod_congr rfl fun j _ => by simp

/-- **Lemma 4.2.1.1, equation (14)** of Arora–Safra.

`A` satisfies every clause iff the clause product vanishes at every clause and *every* variable
triple.  Both directions use that a product in a field is zero exactly when some factor is. -/
theorem clauseProduct_eq_zero_iff [DecidableEq ι] [Fintype κ]
    (var : Fin 3 → κ → ι) (pol : Fin 3 → κ → F) (A : ι → F) :
    (∀ (c : κ) (v : Fin 3 → ι), clauseProduct var pol A c v = 0) ↔
      ∀ c : κ, ∃ j : Fin 3, LiteralTrue var pol A j c := by
  classical
  constructor
  · intro h c
    have hdiag := h c (fun j => var j c)
    rw [clauseProduct_diag] at hdiag
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hdiag
    exact ⟨j, by unfold LiteralTrue; linear_combination -hj⟩
  · intro h c v
    by_cases hdiag : ∀ j : Fin 3, v j = var j c
    · obtain ⟨j, hj⟩ := h c
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hdiag j]
      unfold LiteralTrue at hj
      simp [hj]
    · push Not at hdiag
      obtain ⟨j, hj⟩ := hdiag
      exact clauseProduct_eq_zero_of_ne var pol A c v j hj

/-! ## The polynomial `g_A` and its degree

Arora–Safra form `g_A` by replacing `χⱼ`, `sⱼ` and `A` by their degree-`h` extensions, and record
`deg g_A = 3 · 2 · h = 6h`.  The degree bound is a general fact about a
product of three differences, so it is proved here for arbitrary factors. -/

/-- `g_A` in polynomial form: the product over the three literal
slots of `χ̂ⱼ · (ŝⱼ − Â)`. -/
def algebraicClausePoly {N : ℕ} (chiHat sHat aHat : Fin 3 → MvPolynomial (Fin N) F) :
    MvPolynomial (Fin N) F :=
  ∏ j : Fin 3, chiHat j * (sHat j - aHat j)

/-- **`deg g_A ≤ 6h`**: each of the three factors has degree at
most `2h`, since `χ̂ⱼ`, `ŝⱼ` and `Â` all have degree at most `h`. -/
theorem algebraicClausePoly_totalDegree_le {N h : ℕ}
    (chiHat sHat aHat : Fin 3 → MvPolynomial (Fin N) F)
    (hchi : ∀ j, (chiHat j).totalDegree ≤ h)
    (hs : ∀ j, (sHat j).totalDegree ≤ h)
    (ha : ∀ j, (aHat j).totalDegree ≤ h) :
    (algebraicClausePoly chiHat sHat aHat).totalDegree ≤ 6 * h := by
  classical
  have hfactor : ∀ j : Fin 3,
      (chiHat j * (sHat j - aHat j)).totalDegree ≤ 2 * h := by
    intro j
    have hsub : (sHat j - aHat j).totalDegree ≤ h := by
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hs j) (ha j))
    calc
      (chiHat j * (sHat j - aHat j)).totalDegree ≤
          (chiHat j).totalDegree + (sHat j - aHat j).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ h + h := Nat.add_le_add (hchi j) hsub
      _ = 2 * h := by ring
  calc
    (algebraicClausePoly chiHat sHat aHat).totalDegree ≤
        ∑ j : Fin 3, (chiHat j * (sHat j - aHat j)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _j : Fin 3, 2 * h := Finset.sum_le_sum fun j _ => hfactor j
    _ = 6 * h := by simp [Finset.sum_const]; ring

/-! ## From (14) to (17): the extension step

Arora–Safra replace `χⱼ`, `sⱼ` and `A` by their degree-`h` polynomial
extensions and note that conditions (14) and (15) are equivalent "because, by definition, the
polynomial extension of a function takes the same values on the underlying cube as the function
itself".  They then restate this as (17): `A` is a satisfying polynomial iff `g_A` is `0` at
every point of `[0,h]^{4m}`.

`algebraicClausePoly_eq_zero_iff` below is (17).  Its hypotheses are exactly the "agrees on the
cube" property, which for the arithmetization of `PCP.Polynomial.Arithmetization` is
`PCP.eval_lowDegreeExtensionOfAssignment`.  The identification of `[0,h]^{4m}` with
(clause, variable triple) is Arora–Safra's identification of `[0,h]^m` with `{1, …, n}`, and is
carried here by the `points` parameter. -/

/-- Evaluating `g_A` is evaluating the three factors. -/
theorem eval_algebraicClausePoly {N : ℕ} (chiHat sHat aHat : Fin 3 → MvPolynomial (Fin N) F)
    (x : Fin N → F) :
    MvPolynomial.eval x (algebraicClausePoly chiHat sHat aHat) =
      ∏ j : Fin 3, MvPolynomial.eval x (chiHat j) *
        (MvPolynomial.eval x (sHat j) - MvPolynomial.eval x (aHat j)) := by
  unfold algebraicClausePoly
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [map_mul, map_sub]

/-- **Lemma 4.2.1.1, condition (17)** of Arora–Safra.

`A` is a satisfying polynomial iff `g_A` vanishes at every cube point.  The three hypotheses are
the defining property of the polynomial extension: at the grid point indexed by a clause and a
variable triple, `χ̂ⱼ`, `ŝⱼ` and `Â` take the values of `χⱼ`, `sⱼ` and `A`. -/
theorem algebraicClausePoly_eq_zero_iff [DecidableEq ι] [Fintype κ] {N : ℕ}
    (var : Fin 3 → κ → ι) (pol : Fin 3 → κ → F) (A : ι → F)
    (chiHat sHat aHat : Fin 3 → MvPolynomial (Fin N) F)
    (points : κ → (Fin 3 → ι) → (Fin N → F))
    (hchi : ∀ c v j, MvPolynomial.eval (points c v) (chiHat j) =
      if v j = var j c then (1 : F) else 0)
    (hs : ∀ c v j, MvPolynomial.eval (points c v) (sHat j) = pol j c)
    (ha : ∀ c v j, MvPolynomial.eval (points c v) (aHat j) = A (v j)) :
    (∀ (c : κ) (v : Fin 3 → ι),
        MvPolynomial.eval (points c v) (algebraicClausePoly chiHat sHat aHat) = 0) ↔
      ∀ c : κ, ∃ j : Fin 3, LiteralTrue var pol A j c := by
  classical
  have hpoint : ∀ (c : κ) (v : Fin 3 → ι),
      MvPolynomial.eval (points c v) (algebraicClausePoly chiHat sHat aHat) =
        clauseProduct var pol A c v := by
    intro c v
    rw [eval_algebraicClausePoly]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hchi c v j, hs c v j, ha c v j]
  constructor
  · intro h
    refine (clauseProduct_eq_zero_iff var pol A).1 ?_
    intro c v
    rw [← hpoint c v]
    exact h c v
  · intro h c v
    rw [hpoint c v]
    exact (clauseProduct_eq_zero_iff var pol A).2 h c v

/-! ## The projection structure `ρᵢ`

In Arora–Sudan's description of `V₂` (§B.2) the verifier has to "compute projection functions
`ρᵢ : F^m → F^m`, for
`i ∈ {1,…,p}`", and both of its clauses are stated relative to them:

* **completeness** asks for an `f_{p+1}` with `fᵢ(x) = f_{p+1}(ρᵢ(x))` for all `i, x` —
  i.e. the `p` block oracles are *restrictions* of the single global one.  This is Arora–Safra's
  §4.4 concatenation property, `σ₁⁻¹(f) = σ⁻¹(f₁) ∘ ⋯ ∘ σ⁻¹(f_p)`,
  read on the nose rather than up to closeness;
* **soundness** assumes `f_{p+1}` has total degree at most `d`, that
  `fᵢ = f_{p+1} ∘ ρᵢ`, *and* that each `fᵢ` is a low-degree extension of `aᵢ`.

The projections are affine — each is a block-index inclusion extended linearly — which is what
makes the last of those three simultaneously satisfiable, and is the content of this section:
composing a degree-`d` polynomial with a `ρᵢ` again gives a polynomial of degree at most `d`, so
the soundness clause's three assumptions are consistent rather than over-determined. -/

/-- **The `p` block projections** of `V₂`'s description, presented by their coordinate
polynomials.  Requiring each coordinate to have total degree at most `1` is exactly "affine", and
is what Arora–Safra's block-index inclusion satisfies. -/
structure BlockProjection (F : Type*) [CommRing F] (m p : ℕ) where
  /-- The `j`-th coordinate of `ρᵢ`. -/
  coord : Fin p → Fin m → MvPolynomial (Fin m) F
  /-- Each `ρᵢ` is affine. -/
  coord_degree : ∀ i j, (coord i j).totalDegree ≤ 1

namespace BlockProjection

variable {F : Type*} [CommRing F] {m p : ℕ}

/-- `ρᵢ : F^m → F^m`. -/
def rho (ρ : BlockProjection F m p) (i : Fin p) (x : Fin m → F) : Fin m → F :=
  fun j => MvPolynomial.eval x (ρ.coord i j)

/-- The pullback `P ∘ ρᵢ`, as a polynomial. -/
def pullback (ρ : BlockProjection F m p) (i : Fin p) (P : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin m) F :=
  MvPolynomial.bind₁ (ρ.coord i) P

/-- The pullback computes the composite: this is `fᵢ(x) = f_{p+1}(ρᵢ(x))` at the level of
polynomials. -/
theorem eval_pullback (ρ : BlockProjection F m p) (i : Fin p) (P : MvPolynomial (Fin m) F)
    (x : Fin m → F) :
    MvPolynomial.eval x (ρ.pullback i P) = MvPolynomial.eval (ρ.rho i x) P := by
  rw [pullback, PCP.HarshaSudan.eval_bind₁']
  rfl

/-- **Affine projections do not raise degree.**  This is why `V₂`'s soundness property may assume
`deg f_{p+1} ≤ d` *and* that every `fᵢ = f_{p+1} ∘ ρᵢ` is a degree-`d` extension at the same
time. -/
theorem totalDegree_pullback_le (ρ : BlockProjection F m p) (i : Fin p)
    (P : MvPolynomial (Fin m) F) :
    (ρ.pullback i P).totalDegree ≤ P.totalDegree := by
  classical
  exact PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one (ρ.coord i) (ρ.coord_degree i) P

/-- **The soundness clause is well-posed.**  Given a global oracle of
total degree at most `d`, each projected block oracle *is* a polynomial of total degree at most
`d`; so requiring the `fᵢ` to be low-degree extensions on top of the projection identity places no
further restriction on `f_{p+1}`.

This is the fact the composed verifier of Lemma 31 needs in order to hand `V₂` a
low-degree family: the prover `π_f` of the composed verifier supplies `f_R`, and the `πᵢ'` supply
its projections. -/
theorem exists_projected_polynomial (ρ : BlockProjection F m p) (i : Fin p)
    (P : MvPolynomial (Fin m) F) {d : ℕ} (hP : P.totalDegree ≤ d) :
    ∃ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d ∧
      ∀ x : Fin m → F, MvPolynomial.eval x Q = MvPolynomial.eval (ρ.rho i x) P :=
  ⟨ρ.pullback i P, (ρ.totalDegree_pullback_le i P).trans hP, ρ.eval_pullback i P⟩

/-- The completeness witness of clause (1) of `V₂`'s completeness property: from a single
global oracle, the `p` block oracles defined as its projections satisfy the identity on the nose,
and all have degree at most that of the global one. -/
theorem projected_family (ρ : BlockProjection F m p) (P : MvPolynomial (Fin m) F) {d : ℕ}
    (hP : P.totalDegree ≤ d) :
    ∃ Q : Fin p → MvPolynomial (Fin m) F,
      (∀ i, (Q i).totalDegree ≤ d) ∧
      (∀ (i : Fin p) (x : Fin m → F),
        MvPolynomial.eval x (Q i) = MvPolynomial.eval (ρ.rho i x) P) :=
  ⟨fun i => ρ.pullback i P, fun i => (ρ.totalDegree_pullback_le i P).trans hP,
    fun i => ρ.eval_pullback i P⟩

end BlockProjection

/-! ## The grid-vanishing check (condition (17) → Corollary 2.10)

Condition (17) says `g_A` vanishes at every point `points c v`.  For the verifier this has to be
turned into a statement about the *product grid* `H^N`, because that is the form in which a
vanishing claim becomes checkable by a polynomial identity test:
`PCP.ABSSW.exists_zeroGridVanishingCertificate` ("Corollary 2.10") converts vanishing on `H^N`
into a certificate polynomial of no larger degree together with two global identities, and those
identities are testable with Schwartz–Zippel error `poly(N, deg)/|F|`.

Going through the certificate rather than a zero-tester family matters for `V₂`: the zero-tester
family has a *constant* soundness error (`1/8`), which the low-error clause of Lemma 31 cannot
absorb, whereas `poly(N, 6h)/|F|` shrinks with the field.

The one thing (17) does not supply is that the clause/variable-triple indexing *covers* the grid.
Arora–Safra identify `[0,h]^m` with `{1,…,n}`; `hcover` is that
identification's surjectivity.  It is a property of the indexing map `points`, discharged by
whatever concrete encoding the verifier fixes, and says nothing about `A`. -/

section GridVanishing

variable {N : ℕ}

/-- (17)'s pointwise vanishing, transported along the grid indexing: if `A` satisfies every
clause then `g_A` vanishes at every point of the product grid `H^N`. -/
theorem algebraicClausePoly_vanishesOn_grid [DecidableEq ι] [Fintype κ]
    (var : Fin 3 → κ → ι) (pol : Fin 3 → κ → F) (A : ι → F)
    (chiHat sHat aHat : Fin 3 → MvPolynomial (Fin N) F)
    (points : κ → (Fin 3 → ι) → (Fin N → F)) (H : Finset F)
    (hchiEval : ∀ c v j, MvPolynomial.eval (points c v) (chiHat j) =
      if v j = var j c then (1 : F) else 0)
    (hsEval : ∀ c v j, MvPolynomial.eval (points c v) (sHat j) = pol j c)
    (haEval : ∀ c v j, MvPolynomial.eval (points c v) (aHat j) = A (v j))
    (hcover : ∀ x : Fin N → F, (∀ i, x i ∈ H) → ∃ c v, points c v = x)
    (hsat : ∀ c : κ, ∃ j : Fin 3, LiteralTrue var pol A j c)
    (x : Fin N → F) (hx : ∀ i, x i ∈ H) :
    MvPolynomial.eval x (algebraicClausePoly chiHat sHat aHat) = 0 := by
  obtain ⟨c, v, rfl⟩ := hcover x hx
  exact (algebraicClausePoly_eq_zero_iff var pol A chiHat sHat aHat points
    hchiEval hsEval haEval).2 hsat c v

/-- **The grid-vanishing check's completeness witness.**  A satisfying assignment yields a
degree-`6h` certificate that `g_A` vanishes on `H^N`, in the two-identity form Algorithm 7
tests: the certificate is `0` at every origin point `(a, 0)`, and reproduces `g_A` at every
graph point `(a, Z_H(a))`.

Degree `6h` is `algebraicClausePoly_totalDegree_le`, i.e. Arora–Safra's
`deg g_A = 3 · 2 · h`; Corollary 2.10 does not increase it. -/
theorem exists_algebraicClausePoly_certificate [DecidableEq ι] [Fintype κ] {h : ℕ}
    (var : Fin 3 → κ → ι) (pol : Fin 3 → κ → F) (A : ι → F)
    (chiHat sHat aHat : Fin 3 → MvPolynomial (Fin N) F)
    (points : κ → (Fin 3 → ι) → (Fin N → F)) (H : Finset F) (hH : H.Nonempty)
    (hchiDeg : ∀ j, (chiHat j).totalDegree ≤ h)
    (hsDeg : ∀ j, (sHat j).totalDegree ≤ h)
    (haDeg : ∀ j, (aHat j).totalDegree ≤ h)
    (hchiEval : ∀ c v j, MvPolynomial.eval (points c v) (chiHat j) =
      if v j = var j c then (1 : F) else 0)
    (hsEval : ∀ c v j, MvPolynomial.eval (points c v) (sHat j) = pol j c)
    (haEval : ∀ c v j, MvPolynomial.eval (points c v) (aHat j) = A (v j))
    (hcover : ∀ x : Fin N → F, (∀ i, x i ∈ H) → ∃ c v, points c v = x)
    (hsat : ∀ c : κ, ∃ j : Fin 3, LiteralTrue var pol A j c) :
    ∃ M : MvPolynomial (Fin (N + N)) F,
      M.totalDegree ≤ 6 * h ∧
      (∀ a : Fin N → F, MvPolynomial.eval (PCP.ABSSW.zeroGridOrigin a) M = 0) ∧
      (∀ a : Fin N → F,
        MvPolynomial.eval
            (PCP.ABSSW.zeroGridGraphPoint
              (fun x i => MvPolynomial.eval x (PCP.ABSSW.zeroGridVanishingMap H i)) a) M =
          MvPolynomial.eval a (algebraicClausePoly chiHat sHat aHat)) := by
  obtain ⟨M, hdeg, horigin, hgraph⟩ :=
    PCP.ABSSW.exists_zeroGridVanishingCertificate H hH
      (algebraicClausePoly chiHat sHat aHat)
      (fun a ha => algebraicClausePoly_vanishesOn_grid var pol A chiHat sHat aHat points H
        hchiEval hsEval haEval hcover hsat a ha)
  exact ⟨M, hdeg.trans (algebraicClausePoly_totalDegree_le chiHat sHat aHat
    hchiDeg hsDeg haDeg), horigin, hgraph⟩

end GridVanishing

end

end AroraSafra
end
end PCP.HarshaSudan
