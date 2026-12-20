import PCP.HarshaSudan.AP.Basic
import PCP.Polynomial.SchwartzZippel
import PCP.Polynomial.Arithmetization
import PCP.MRAlmostLinear.PowerSubstitution

/-!
# Appendix B.1: Polynomial Evolution (`PE`), Lemma 26 and Proposition 27

> Prahladh Harsha, Madhu Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

This file formalizes **Appendix B.1**: the intermediate problem
**Polynomial Evolution** (Definitions 24 and 25), the two families of polynomial construction
rules built from an `AP_{m,h}` instance, the sum-check-style zero-set
amplification, **Lemma 26** and **Proposition 27**.

## Main definitions

* `PCP.HarshaSudan.PolyRule` — Definition 24, a polynomial construction rule, i.e.
  a map on `MvPolynomial (Fin m) F`.  No degree bound is part of the definition: each concrete
  rule below comes with its own degree lemma.
* `PCP.HarshaSudan.peIterate`, `PCP.HarshaSudan.PEInstance`, `PCP.HarshaSudan.PEInstance.Accepts`
  — Definition 25.
* `PCP.HarshaSudan.substCoord`, `PCP.HarshaSudan.zeroAmplifyRule` — the generic rules
  `R_2, …, R_{m+1}`, `q(r̄, r_i, x̄) = ∑_{j=1}^{|H|} p(r̄, h_j, x̄)·r_i^j`.
* `PCP.HarshaSudan.matrixSubst`, `PCP.HarshaSudan.ruleOne` — the instance-dependent rule `R_1`.
* `PCP.HarshaSudan.apRules` — the `m+1` rules produced from an `AP_{m,h}` instance.

## Main results

* `PCP.HarshaSudan.zeroAmplifyRule_vanishesOn_iff` — the core zero-set amplification step.
* `PCP.HarshaSudan.apInstance_reduces_to_pe` — **Lemma 26**, in its corrected form (see the errata).
* `PCP.HarshaSudan.prop27_completeness`, `PCP.HarshaSudan.prop27_soundness` — **Proposition 27**.

## Errata in Appendix B.1

1. **The amplification in the proof of Lemma 26 needs `|H| < |𝔽|`.**  The paper writes "if
   `∃h ∈ H, p(h) ≠ 0`, then `q` is a non-zero polynomial and hence is not identically zero",
   conflating *nonzero polynomial* with *nonzero function*.  Over a finite field a nonzero
   polynomial of degree `≥ |𝔽|` can vanish identically as a function, so the step needs
   `|H| < |𝔽|`.  This does follow from Lemma 26's standing hypothesis `q ≥ c·m·h`, but the
   hypothesis is not invoked at that point and the amplification claim is stated without it.
   `zeroAmplifyRule_vanishesOn_iff` therefore takes `hHF : Hgrid.card < Fintype.card F`.

2. **`p_0|_{H^m}` need not be an `H`-valued assignment.**  Definition 7 (§3.1) asks for an
   assignment `A : H^m → H`, whereas the proof
   of Lemma 26 only observes that "any polynomial `Ŝ : 𝔽^m → 𝔽` can be interpreted as an
   assignment from `H^m` to `𝔽`" — and then concludes that
   "`p_1|_{H^m} ≡ 0` iff the polynomial `p_0` represents an assignment `A` that satisfies the
   instance".  The `𝔽`-valued reading is strictly weaker, and the `PE ⇒ AP` direction of Lemma 26
   is **false** as literally stated.  Counterexample: `H = 𝔽_2 ⊆ 𝔽 = 𝔽_64`, `m = 1`, `T ≡ 0`,
   every `ρ_i` the identity matrix, and `ψ(y_0, y_1, …, y_6) = y_1^3 + y_1 + 1` (so `c = 3`, and
   `(c+1)·m·h = 8 < 64 = |𝔽|`, satisfying Lemma 26's field-size requirement).  Over `H = 𝔽_2`
   we have `0^3+0+1 = 1` and `1^3+1+1 = 1`, so **no** assignment `A : H^1 → H` satisfies the
   instance.  But `X^3+X+1` is irreducible over `𝔽_2`, hence splits in `𝔽_8 ⊆ 𝔽_64`: taking
   `p_0` to be the constant polynomial `α` for a root `α ∈ 𝔽_64` (total degree `0 ≤ m·h = 2`)
   makes `p_1 ≡ 0`, hence `p_{m+1} ≡ 0`, so the `PE` instance is accepted.
   Accordingly `apInstance_reduces_to_pe` below states the equivalence that holds, against the
   `𝔽`-valued relaxation `APInstance.AcceptsOver`; the implication `I.Accepts → I.AcceptsOver ι`
   is proved separately as `APInstance.acceptsOver_of_accepts`, giving the true half of the
   paper's claimed `⟺` in the form the rest of Appendix B uses.

3. **Dropped rule subscripts.**  Definition 25, the proof of Lemma 26 and the proof of
   Proposition 27 write `R^{p_{i-1}}` where the rule
   index is meant: `R_i^{p_{i-1}}`.  §B.1 also alternates between `p_{m+1}` (the last polynomial)
   and `R_{m+1}` (the last rule): there are `m+1` rules `R_1, …, R_{m+1}` and `m+2` polynomials
   `p_0, …, p_{m+1}`.

4. **Definition 25** writes "`d ≤ b(n)` are integers" for the single integer
   `d`.

5. **Proposition 27's two halves do not match up.**  Completeness claims
   "each of the polynomials `p_1, …, p_{m+1}` are of degree at most `cmh`", while soundness
   argues that "each of the polynomials `R_i^{p_{i-1}}` have degree at most
   `(c+1)mh`" — the extra `mh` being exactly what the `m` amplification rules contribute.  But
   the completeness claim is not justified by the construction: `p_{i+1} = ∑_j p_i(…,h_j,…) r_i^j`
   has total degree up to `deg p_i + |H|` (the substitution `x_i ↦ h_j` need not lower the total
   degree at all — take any monomial of `p_i` not involving `x_i`), so all the construction gives
   is `deg p_{k+1} ≤ c·m·h + k·h`, i.e. `(c+1)mh` at `k = m`, not `cmh`.
   `prop27_completeness` below therefore states the `(c+1)mh` bound.  (Soundness is stated with
   the paper's own `cmh` hypothesis on the *given* `p_1, …, p_{m+1}`, under which the paper's
   `(c+1)mh/q` threshold is correct — so with the proved completeness bound the two halves need
   the threshold raised to `(c+2)mh/q` to compose.)
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

noncomputable section

/-! ## Definitions 24 and 25 -/

/-- **Definition 24**: a *polynomial construction rule* over `F` on `m`
variables, i.e. a map taking a polynomial `p : F^m → F` to a polynomial `q : F^m → F`.

No degree bound is part of the definition: each concrete rule below (`ruleOne`,
`zeroAmplifyRule`) comes with its own degree lemma. -/
abbrev PolyRule (F : Type*) [CommRing F] (m : ℕ) : Type _ :=
  MvPolynomial (Fin m) F → MvPolynomial (Fin m) F

/-- The sequence `p_0, p_1, …` of Definition 25, `p_i ≜ R_i^{p_{i-1}}`.  Indices past the
last rule leave the polynomial unchanged (never used: we only ever evaluate at `k ≤ l`). -/
def peIterate {F : Type*} [CommRing F] {m l : ℕ} (R : Fin l → PolyRule F m)
    (p₀ : MvPolynomial (Fin m) F) : ℕ → MvPolynomial (Fin m) F
  | 0 => p₀
  | (k + 1) => if h : k < l then R ⟨k, h⟩ (peIterate R p₀ k) else peIterate R p₀ k

@[simp] theorem peIterate_zero {F : Type*} [CommRing F] {m l : ℕ} (R : Fin l → PolyRule F m)
    (p₀ : MvPolynomial (Fin m) F) : peIterate R p₀ 0 = p₀ := rfl

theorem peIterate_succ {F : Type*} [CommRing F] {m l : ℕ} (R : Fin l → PolyRule F m)
    (p₀ : MvPolynomial (Fin m) F) {k : ℕ} (h : k < l) :
    peIterate R p₀ (k + 1) = R ⟨k, h⟩ (peIterate R p₀ k) := by
  simp [peIterate, h]

/-- **Definition 25**: an instance `(1^n, d, 𝔽; R_1, …, R_l)` of `PE_{m,b,q}`.
The degree bound `d` is supplied to `Accepts` (it is a property of the *question*, not of the
rules), and `𝔽`, `m`, `l` are the type/dimension parameters. -/
structure PEInstance (F : Type*) [Field F] (m l : ℕ) where
  /-- The `l` polynomial construction rules `R_1, …, R_l`. -/
  R : Fin l → PolyRule F m

/-- **Definition 25**: the instance is accepted at degree bound `d` if some
`p_0` of total degree at most `d` evolves, under `R_1, …, R_l`, to the identically zero
polynomial. -/
def PEInstance.Accepts {F : Type*} [Field F] {m l : ℕ} (I : PEInstance F m l) (d : ℕ) : Prop :=
  ∃ p₀ : MvPolynomial (Fin m) F, p₀.totalDegree ≤ d ∧ peIterate I.R p₀ l = 0

/-! ## Substituting a constant into one coordinate -/

section Subst

variable {F : Type*} [CommRing F] {m : ℕ}

/-- Substitute the constant `c` for the `i`-th variable, leaving the others alone. -/
def substCoord (i : Fin m) (c : F) (p : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.bind₁ (Function.update MvPolynomial.X i (MvPolynomial.C c)) p

/-- Evaluation commutes with a substitution `bind₁`. -/
theorem eval_bind₁' {σ τ : Type*} (f : σ → MvPolynomial τ F) (p : MvPolynomial σ F)
    (x : τ → F) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.bind₁_X_right]

@[simp] theorem eval_substCoord (i : Fin m) (c : F) (p : MvPolynomial (Fin m) F)
    (x : Fin m → F) :
    MvPolynomial.eval x (substCoord i c p) =
      MvPolynomial.eval (Function.update x i c) p := by
  classical
  have hfun : (fun j => MvPolynomial.eval x
      (Function.update (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F) i
        (MvPolynomial.C c) j)) = Function.update x i c := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [substCoord, eval_bind₁', hfun]

/-- Each coordinate of the substitution `Function.update X i (C c)` has total degree at most `1`.
-/
theorem totalDegree_update_X_le (i : Fin m) (c : F) (j : Fin m) :
    (Function.update (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F) i
      (MvPolynomial.C c) j).totalDegree ≤ 1 := by
  classical
  by_cases hj : j = i
  · subst hj; simp
  · simp only [Function.update_of_ne hj]
    rw [MvPolynomial.X]
    simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : F)

theorem totalDegree_substCoord_le (i : Fin m) (c : F) (p : MvPolynomial (Fin m) F) :
    (substCoord i c p).totalDegree ≤ p.totalDegree := by
  classical
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := Fin m) (τ := Fin m)
    (Function.update (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F) i (MvPolynomial.C c))
    (D := 1) (totalDegree_update_X_le i c) p
  rw [MvPolynomial.aeval_eq_bind₁] at h
  simpa [substCoord] using h

end Subst

/-! ## The zero-set amplification rules `R_2, …, R_{m+1}` -/

section Amplify

variable {F : Type*} [Field F] {m : ℕ}

/-- The rule `R_{i+1}` of the proof of Lemma 26:
`q(r̄, r_i, x̄) ≜ ∑_{j=1}^{|H|} p(r̄, h_j, x̄) · r_i^j`,
where `enum` is the paper's enumeration `H = {h_1, …, h_{|H|}}`. -/
def zeroAmplifyRule (Hgrid : Finset F) (enum : Fin Hgrid.card ≃ Hgrid) (i : Fin m) :
    PolyRule F m := fun p =>
  ∑ j : Fin Hgrid.card,
    substCoord i ((enum j : F)) p * MvPolynomial.X i ^ (j.val + 1)

theorem eval_zeroAmplifyRule (Hgrid : Finset F) (enum : Fin Hgrid.card ≃ Hgrid) (i : Fin m)
    (p : MvPolynomial (Fin m) F) (x : Fin m → F) :
    MvPolynomial.eval x (zeroAmplifyRule Hgrid enum i p) =
      ∑ j : Fin Hgrid.card,
        MvPolynomial.eval (Function.update x i ((enum j : F))) p * x i ^ (j.val + 1) := by
  classical
  simp [zeroAmplifyRule]

theorem totalDegree_zeroAmplifyRule_le (Hgrid : Finset F) (enum : Fin Hgrid.card ≃ Hgrid)
    (i : Fin m) (p : MvPolynomial (Fin m) F) :
    (zeroAmplifyRule Hgrid enum i p).totalDegree ≤ p.totalDegree + Hgrid.card := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (substCoord i ((enum j : F)) p).totalDegree ≤ p.totalDegree :=
    totalDegree_substCoord_le _ _ _
  have h2 : ((MvPolynomial.X i : MvPolynomial (Fin m) F) ^ (j.val + 1)).totalDegree
      ≤ j.val + 1 := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simp
  have h3 : j.val + 1 ≤ Hgrid.card := j.isLt
  omega

end Amplify

/-! ## The univariate step -/

section Univariate

variable {F : Type*} [Field F] [Fintype F]

/-- The univariate heart of the amplification, **with the missing hypothesis
`N < |𝔽|`** (see errata 1 in the module docstring): if `∑_{j<N} c_j r^{j+1} = 0` for every
`r ∈ 𝔽` and `N < |𝔽|`, then every `c_j` vanishes. -/
theorem eq_zero_of_forall_sum_pow_eq_zero {N : ℕ} (hN : N < Fintype.card F)
    (c : Fin N → F) (h : ∀ r : F, ∑ j : Fin N, c j * r ^ (j.val + 1) = 0) (j : Fin N) :
    c j = 0 := by
  classical
  set Q : Polynomial F :=
    ∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ (j.val + 1) with hQ
  have hdeg : Q.natDegree ≤ N := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp
  have heval : ∀ r : F, Polynomial.eval r Q = 0 := by
    intro r
    simpa [hQ, Polynomial.eval_finsetSum] using h r
  have hQ0 : Q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (ι := F) (f := id) Q
      Function.injective_id (fun r => heval r) (lt_of_le_of_lt hdeg hN)
  have hcoeff : Q.coeff (j.val + 1) = c j := by
    rw [hQ, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro k _ hk
      have hne : (j.val + 1) ≠ (k.val + 1) := by
        intro hh
        exact hk (Fin.val_injective (by omega : (k : ℕ) = (j : ℕ)))
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [ite_eq_right hne, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← hcoeff, hQ0, Polynomial.coeff_zero]

end Univariate

/-! ## The zero-set amplification step -/

section AmplifyCore

variable {F : Type*} [Field F] [Fintype F] {m : ℕ}

/-- **The core theorem of Appendix B.1**:

`p_{i+1}|_{𝔽^i × H^{m-i}} ≡ 0 ⟺ p_i|_{𝔽^{i-1} × H^{m-i+1}} ≡ 0`,

stated for an arbitrary product grid `G` whose `i`-th factor is `H`: applying `zeroAmplifyRule`
in coordinate `i` trades vanishing on `G` for vanishing on `G` with the `i`-th factor widened to
all of `𝔽`.

The hypothesis `hHF : |H| < |𝔽|` is **missing from the paper**; see errata 1 in the module
docstring. -/
theorem zeroAmplifyRule_vanishesOn_iff
    (Hgrid : Finset F) (enum : Fin Hgrid.card ≃ Hgrid) (i : Fin m)
    (hHF : Hgrid.card < Fintype.card F)
    (G : Fin m → Finset F) (hGi : G i = Hgrid) (p : MvPolynomial (Fin m) F) :
    (∀ x ∈ Fintype.piFinset (Function.update G i Finset.univ),
        MvPolynomial.eval x (zeroAmplifyRule Hgrid enum i p) = 0)
      ↔ (∀ x ∈ Fintype.piFinset G, MvPolynomial.eval x p = 0) := by
  classical
  constructor
  · intro hq y hy
    have hyi : y i ∈ Hgrid := hGi ▸ (Fintype.mem_piFinset.mp hy i)
    -- the univariate polynomial `∑_j p(…, h_j, …) r^j` vanishes identically on `𝔽`
    have key : ∀ r : F,
        ∑ j : Fin Hgrid.card,
          MvPolynomial.eval (Function.update y i ((enum j : F))) p * r ^ (j.val + 1) = 0 := by
      intro r
      have hmem : Function.update y i r ∈
          Fintype.piFinset (Function.update G i Finset.univ) := by
        rw [Fintype.mem_piFinset]
        intro a
        by_cases ha : a = i
        · subst ha; simp
        · simpa [Function.update_of_ne ha] using Fintype.mem_piFinset.mp hy a
      have hz := hq _ hmem
      rw [eval_zeroAmplifyRule] at hz
      simpa [Function.update_idem] using hz
    have hcoef := eq_zero_of_forall_sum_pow_eq_zero (F := F) hHF _ key
      (enum.symm ⟨y i, hyi⟩)
    have hval : ((enum (enum.symm ⟨y i, hyi⟩) : Hgrid) : F) = y i := by simp
    rw [hval] at hcoef
    simpa using hcoef
  · intro hp x hx
    rw [eval_zeroAmplifyRule]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmem : Function.update x i ((enum j : F)) ∈ Fintype.piFinset G := by
      rw [Fintype.mem_piFinset]
      intro a
      by_cases ha : a = i
      · subst ha
        simp [hGi]
      · simpa [Function.update_of_ne ha] using Fintype.mem_piFinset.mp hx a
    rw [hp _ hmem, zero_mul]

end AmplifyCore

/-! ## The instance-dependent rule `R_1` -/

section RuleOne

variable {F : Type*} [CommRing F] {m : ℕ}

/-- `x ↦ A·x` as an `m`-tuple of linear forms: the extension `ρ̂_i : 𝔽^m → 𝔽^m` of the linear map
`ρ_i`. -/
def matrixSubst (A : Matrix (Fin m) (Fin m) F) : Fin m → MvPolynomial (Fin m) F :=
  fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j

@[simp] theorem eval_matrixSubst (A : Matrix (Fin m) (Fin m) F) (x : Fin m → F) (i : Fin m) :
    MvPolynomial.eval x (matrixSubst A i) = A.mulVec x i := by
  simp [matrixSubst, Matrix.mulVec, dotProduct]

theorem totalDegree_matrixSubst_le (A : Matrix (Fin m) (Fin m) F) (i : Fin m) :
    (matrixSubst A i).totalDegree ≤ 1 := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (MvPolynomial.C (A i j) : MvPolynomial (Fin m) F).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hX : (MvPolynomial.X j : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]
    simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : F)
  omega

/-- The seven polynomials substituted into `ψ̂` by the rule `R_1`:
`(T̂, p_0 ∘ ρ̂_1, …, p_0 ∘ ρ̂_6)`.  Same shape as `PCP.HarshaSudan.APInstance.args`. -/
def ruleOneSubst (That : MvPolynomial (Fin m) F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (p₀ : MvPolynomial (Fin m) F) :
    Fin 7 → MvPolynomial (Fin m) F :=
  Fin.cons That (fun i : Fin 6 => MvPolynomial.bind₁ (matrixSubst (rhoHat i)) p₀)

/-- **The rule `R_1`**:
`p_1(x) ≜ ψ̂(T̂(x), p_0(ρ̂_1 x), …, p_0(ρ̂_6 x))`. -/
def ruleOne (That : MvPolynomial (Fin m) F) (psiHat : MvPolynomial (Fin 7) F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) : PolyRule F m := fun p₀ =>
  MvPolynomial.bind₁ (ruleOneSubst That rhoHat p₀) psiHat

theorem eval_ruleOne (That : MvPolynomial (Fin m) F) (psiHat : MvPolynomial (Fin 7) F)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F) (p₀ : MvPolynomial (Fin m) F)
    (x : Fin m → F) :
    MvPolynomial.eval x (ruleOne That psiHat rhoHat p₀) =
      MvPolynomial.eval
        (Fin.cons (MvPolynomial.eval x That)
          (fun i : Fin 6 => MvPolynomial.eval ((rhoHat i).mulVec x) p₀) : Fin 7 → F) psiHat := by
  rw [ruleOne, eval_bind₁']
  have hfun : (fun k : Fin 7 => MvPolynomial.eval x (ruleOneSubst That rhoHat p₀ k)) =
      (Fin.cons (MvPolynomial.eval x That)
        (fun i : Fin 6 => MvPolynomial.eval ((rhoHat i).mulVec x) p₀) : Fin 7 → F) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [ruleOneSubst]
    · intro i
      simp [ruleOneSubst, eval_bind₁']
  rw [hfun]

/-- The degree accounting for `R_1`: `R_1` multiplies the degree by at most
`c = deg ψ`. -/
theorem totalDegree_ruleOne_le {c e : ℕ} (That : MvPolynomial (Fin m) F)
    (psiHat : MvPolynomial (Fin 7) F) (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) F)
    (p₀ : MvPolynomial (Fin m) F)
    (hpsi : psiHat.totalDegree ≤ c) (hT : That.totalDegree ≤ e) (hp : p₀.totalDegree ≤ e) :
    (ruleOne That psiHat rhoHat p₀).totalDegree ≤ c * e := by
  classical
  have hcoord : ∀ k : Fin 7, (ruleOneSubst That rhoHat p₀ k).totalDegree ≤ e := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa [ruleOneSubst] using hT
    · intro i
      have h1 := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
        (R := F) (σ := Fin m) (τ := Fin m) (matrixSubst (rhoHat i)) (D := 1)
        (totalDegree_matrixSubst_le (rhoHat i)) p₀
      rw [MvPolynomial.aeval_eq_bind₁] at h1
      simp only [ruleOneSubst, Fin.cons_succ]
      omega
  have h2 := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := Fin 7) (τ := Fin m) (ruleOneSubst That rhoHat p₀)
    (D := e) hcoord psiHat
  rw [MvPolynomial.aeval_eq_bind₁] at h2
  refine h2.trans ?_
  exact Nat.mul_le_mul_right e hpsi

end RuleOne

/-! ## From vanishing everywhere to vanishing identically -/

section VanishEverywhere

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Over a finite field, a polynomial of total degree smaller than `|𝔽|` that vanishes at every
point of `𝔽^m` is the zero polynomial.  (Schwartz–Zippel, contrapositive.)
This is the step that turns "`p_{m+1}` vanishes on `𝔽^m`" into Definition 25's
"`p_{m+1} ≡ 0`". -/
theorem eq_zero_of_forall_eval_eq_zero_of_totalDegree_lt (p : MvPolynomial (Fin m) F)
    (hdeg : p.totalDegree < Fintype.card F)
    (h : ∀ x : Fin m → F, MvPolynomial.eval x p = 0) : p = 0 := by
  by_contra hp
  have hsz := PCP.mvPolynomial_zero_eventProb_le_totalDegree_div_card (p := p) hp
  have hone : (1 : ℝ) ≤ Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x p = 0) := by
    have hmono := Probability.eventProb_mono (E := fun _ : Fin m → F => True)
      (F := fun x : Fin m → F => MvPolynomial.eval x p = 0) (fun x _ => h x)
    have hconst : Probability.eventProb (fun _ : Fin m → F => True) = 1 := by
      simp [Probability.eventProb_const, Probability.propIndicator]
    rw [hconst] at hmono
    exact hmono
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hlt : (p.totalDegree : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hdeg
  have : (1 : ℝ) < 1 := by
    calc (1 : ℝ) ≤ Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x p = 0) := hone
      _ ≤ (p.totalDegree : ℝ) / (Fintype.card F : ℝ) := hsz
      _ < 1 := by rw [div_lt_one hcard]; exact hlt
  exact absurd this (lt_irrefl 1)

end VanishEverywhere

/-! ## `H ⊆ 𝔽` and interpolation on `H^m` -/

section Grid

variable {H : Type*} [Field H] [Fintype H] {F : Type*} [Field F] [DecidableEq F]

/-- The copy of `H` inside `𝔽` determined by `ι`: the paper's "let `𝔽` be a field of size `q`
such that `H ⊆ 𝔽`". -/
def gridOf (ι : H →+* F) : Finset F := Finset.image ι Finset.univ

theorem mem_gridOf (ι : H →+* F) (a : H) : ι a ∈ gridOf ι := by
  simp [gridOf]

@[simp] theorem card_gridOf (ι : H →+* F) : (gridOf ι).card = Fintype.card H := by
  rw [gridOf, Finset.card_image_of_injective _ ι.injective, Finset.card_univ]

/-- `H`, as a type, is in bijection with its image `gridOf ι ⊆ 𝔽`. -/
def gridEquiv (ι : H →+* F) : H ≃ {x // x ∈ gridOf ι} :=
  Equiv.ofBijective (fun a => ⟨ι a, mem_gridOf ι a⟩)
    ⟨fun a b hab => ι.injective (congrArg Subtype.val hab), by
      rintro ⟨x, hx⟩
      simp only [gridOf, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, by simp [ha]⟩⟩

@[simp] theorem gridEquiv_apply (ι : H →+* F) (a : H) : ((gridEquiv ι a : {x // x ∈ gridOf ι}) : F)
    = ι a := rfl

/-- The enumeration `H = {h_1, …, h_{|H|}}` of the proof of Lemma 26. -/
def gridEnum (ι : H →+* F) : Fin (gridOf ι).card ≃ {x // x ∈ gridOf ι} :=
  (Finset.equivFin (gridOf ι)).symm

variable {m : ℕ}

/-- Interpolation of an `𝔽`-valued function on `H^m` to a polynomial on `𝔽^m` of total degree at
most `m·(|H| - 1)` ("any assignment `S : H^m → H` can be interpolated …"). -/
def gridExtend (ι : H →+* F) (f : (Fin m → H) → F) : MvPolynomial (Fin m) F :=
  DHK.ReedMuller.LDE.gridInterpolation (gridOf ι)
    (fun x : DHK.ReedMuller.LDE.GridPoint (gridOf ι) m => f (fun i => (gridEquiv ι).symm (x i)))

@[simp] theorem eval_gridExtend (ι : H →+* F) (f : (Fin m → H) → F) (y : Fin m → H) :
    MvPolynomial.eval (fun i => ι (y i)) (gridExtend ι f) = f y := by
  unfold gridExtend
  rw [show ((fun i => ι (y i)) : Fin m → F) =
      DHK.ReedMuller.LDE.GridPoint.val (fun i => gridEquiv ι (y i)) from rfl,
    DHK.ReedMuller.LDE.eval_gridInterpolation]
  simp

theorem totalDegree_gridExtend_le (ι : H →+* F) (f : (Fin m → H) → F) :
    (gridExtend ι f).totalDegree ≤ m * (Fintype.card H - 1) := by
  unfold gridExtend
  simpa using DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le (grid := gridOf ι) (m := m) _

end Grid

/-! ## The `𝔽`-valued relaxation of Definition 7 (errata 2) -/

namespace APInstance

variable {H : Type*} [Field H] [Fintype H] {F : Type*} [Field F] {m : ℕ}

/-- The satisfaction notion the reduction of Appendix B.1 produces: an
assignment `A : H^m → 𝔽` (not `H^m → H`) with `ψ̂(ι(T(x)), A(ρ_1 x), …, A(ρ_6 x)) = 0` for every
`x ∈ H^m`.  See errata 2 in the module docstring for why the `H`-valued reading in
the paper is not available. -/
def SatisfiesOver (ι : H →+* F) (I : APInstance H m) (A : (Fin m → H) → F) : Prop :=
  ∀ y : Fin m → H,
    MvPolynomial.eval
      (Fin.cons (ι (I.T y)) (fun i : Fin 6 => A ((I.rho i).mulVec y)) : Fin 7 → F)
      (I.psi.map ι) = 0

/-- The `AP` instance is satisfiable by an `𝔽`-valued assignment: some `A : H^m → 𝔽` satisfies
`SatisfiesOver`. -/
def AcceptsOver (ι : H →+* F) (I : APInstance H m) : Prop :=
  ∃ A : (Fin m → H) → F, I.SatisfiesOver ι A

omit [Fintype H] in
/-- Evaluating the coefficient-transported polynomial at transported points. -/
theorem eval_map_comp {σ : Type*} (ι : H →+* F) (p : MvPolynomial σ H) (g : σ → H) :
    MvPolynomial.eval (fun i => ι (g i)) (p.map ι) = ι (MvPolynomial.eval g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Definition 7's `H`-valued satisfaction is (strictly, see errata 2) stronger than the
`𝔽`-valued relaxation. -/
theorem acceptsOver_of_accepts (ι : H →+* F) (I : APInstance H m) (h : I.Accepts) :
    I.AcceptsOver ι := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun y => ι (A y), fun y => ?_⟩
  have hcons : (Fin.cons (ι (I.T y)) (fun i : Fin 6 => ι (A ((I.rho i).mulVec y))) : Fin 7 → F)
      = fun k => ι (I.args A y k) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [APInstance.args]
    · intro i; simp [APInstance.args]
  rw [hcons, eval_map_comp, hA y, map_zero]

end APInstance

/-! ## The rules produced from an `AP_{m,h}` instance -/

section APRules

variable {H : Type*} [Field H] [Fintype H] {F : Type*} [Field F] [DecidableEq F] {m : ℕ}

/-- `T̂`, the interpolation of `T : H^m → H`. -/
def apThat (ι : H →+* F) (I : APInstance H m) : MvPolynomial (Fin m) F :=
  gridExtend ι (fun y => ι (I.T y))

/-- `ψ̂`, the same polynomial read over `𝔽`. -/
def apPsiHat (ι : H →+* F) (I : APInstance H m) : MvPolynomial (Fin 7) F :=
  I.psi.map ι

/-- `ρ̂_i`, the linear map `ρ_i` read over `𝔽`. -/
def apRhoHat (ι : H →+* F) (I : APInstance H m) (i : Fin 6) : Matrix (Fin m) (Fin m) F :=
  (I.rho i).map ι

/-- **The `m+1` rules of Lemma 26**: `R_1` is `ruleOne`, and
`R_2, …, R_{m+1}` are the zero-set amplifications, one per coordinate. -/
def apRules (ι : H →+* F) (I : APInstance H m) : Fin (m + 1) → PolyRule F m :=
  Fin.cases (ruleOne (apThat ι I) (apPsiHat ι I) (apRhoHat ι I))
    (fun i : Fin m => zeroAmplifyRule (gridOf ι) (gridEnum ι) i)

@[simp] theorem apRules_zero (ι : H →+* F) (I : APInstance H m) :
    apRules ι I 0 = ruleOne (apThat ι I) (apPsiHat ι I) (apRhoHat ι I) := rfl

@[simp] theorem apRules_succ (ι : H →+* F) (I : APInstance H m) (i : Fin m) :
    apRules ι I i.succ = zeroAmplifyRule (gridOf ι) (gridEnum ι) i := rfl

theorem totalDegree_apThat_le (ι : H →+* F) (I : APInstance H m) :
    (apThat ι I).totalDegree ≤ m * Fintype.card H := by
  refine (totalDegree_gridExtend_le ι _).trans ?_
  exact Nat.mul_le_mul_left m (Nat.sub_le _ _)

omit [DecidableEq F] in
theorem totalDegree_apPsiHat_le (ι : H →+* F) (I : APInstance H m) :
    (apPsiHat ι I).totalDegree ≤ I.psiDeg :=
  le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) I.psi_totalDegree_le

omit [Fintype H] [DecidableEq F] in
theorem mulVec_map_apply (A : Matrix (Fin m) (Fin m) H) (ι : H →+* F) (y : Fin m → H) :
    (A.map ι).mulVec (fun j => ι (y j)) = fun i => ι (A.mulVec y i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]

theorem mem_piFinset_gridOf_iff (ι : H →+* F) (x : Fin m → F) :
    x ∈ Fintype.piFinset (fun _ : Fin m => gridOf ι) ↔ ∃ y : Fin m → H, x = fun i => ι (y i) := by
  classical
  rw [Fintype.mem_piFinset]
  constructor
  · intro hx
    refine ⟨fun i => (gridEquiv ι).symm ⟨x i, hx i⟩, ?_⟩
    funext i
    have := (gridEquiv ι).apply_symm_apply ⟨x i, hx i⟩
    exact ((congrArg Subtype.val this).symm)
  · rintro ⟨y, rfl⟩ i
    exact mem_gridOf ι (y i)

/-- The evaluation of `p_1 = R_1^{p_0}` at a grid point. -/
theorem eval_apRules_zero_grid (ι : H →+* F) (I : APInstance H m)
    (p₀ : MvPolynomial (Fin m) F) (y : Fin m → H) :
    MvPolynomial.eval (fun i => ι (y i)) (apRules ι I 0 p₀) =
      MvPolynomial.eval
        (Fin.cons (ι (I.T y))
          (fun i : Fin 6 => MvPolynomial.eval
            (fun j => ι (((I.rho i).mulVec y) j)) p₀) : Fin 7 → F)
        (I.psi.map ι) := by
  rw [apRules_zero, eval_ruleOne]
  have hfun : (Fin.cons (MvPolynomial.eval (fun i => ι (y i)) (apThat ι I))
        (fun i : Fin 6 => MvPolynomial.eval
          ((apRhoHat ι I i).mulVec (fun j => ι (y j))) p₀) : Fin 7 → F)
      = (Fin.cons (ι (I.T y))
          (fun i : Fin 6 => MvPolynomial.eval
            (fun j => ι (((I.rho i).mulVec y) j)) p₀) : Fin 7 → F) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [apThat]
    · intro i
      simp only [Fin.cons_succ]
      rw [apRhoHat, mulVec_map_apply]
  rw [hfun, apPsiHat]

/-- **The equivalence for `p_1` in the proof of Lemma 26, corrected** (errata 2):
`p_1|_{H^m} ≡ 0` iff the `𝔽`-valued assignment read off `p_0|_{H^m}` satisfies the instance. -/
theorem apRules_zero_vanishesOn_grid_iff (ι : H →+* F) (I : APInstance H m)
    (p₀ : MvPolynomial (Fin m) F) :
    (∀ x ∈ Fintype.piFinset (fun _ : Fin m => gridOf ι),
        MvPolynomial.eval x (apRules ι I 0 p₀) = 0)
      ↔ I.SatisfiesOver ι (fun y => MvPolynomial.eval (fun i => ι (y i)) p₀) := by
  constructor
  · intro h y
    have hy : (fun i => ι (y i)) ∈ Fintype.piFinset (fun _ : Fin m => gridOf ι) :=
      (mem_piFinset_gridOf_iff ι _).2 ⟨y, rfl⟩
    have := h _ hy
    rwa [eval_apRules_zero_grid] at this
  · intro h x hx
    obtain ⟨y, rfl⟩ := (mem_piFinset_gridOf_iff ι x).1 hx
    rw [eval_apRules_zero_grid]
    exact h y

end APRules

/-! ## Lemma 26 -/

section Lemma26

variable {H : Type*} [Field H] [Fintype H] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m : ℕ}

/-- The grids `H^m = G_0`, `𝔽 × H^{m-1} = G_1`, …, `G_m = 𝔽^m` of the proof of Lemma 26. -/
def apGrid (ι : H →+* F) (m k : ℕ) : Fin m → Finset F :=
  fun j => if (j : ℕ) < k then Finset.univ else gridOf ι

theorem apGrid_zero (ι : H →+* F) : apGrid ι m 0 = fun _ => gridOf ι := by
  funext j; simp [apGrid]

theorem apGrid_self (ι : H →+* F) : apGrid ι m m = fun _ => Finset.univ := by
  funext j; simp [apGrid, j.isLt]

theorem apGrid_apply_self (ι : H →+* F) (k : ℕ) (hk : k < m) :
    apGrid ι m k ⟨k, hk⟩ = gridOf ι := by
  simp [apGrid]

theorem apGrid_update (ι : H →+* F) (k : ℕ) (hk : k < m) :
    Function.update (apGrid ι m k) ⟨k, hk⟩ Finset.univ = apGrid ι m (k + 1) := by
  classical
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj; simp [apGrid]
  · have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    rw [Function.update_of_ne hj]
    simp only [apGrid]
    by_cases h1 : (j : ℕ) < k
    · simp [h1, Nat.lt_succ_of_lt h1]
    · have h2 : ¬ ((j : ℕ) < k + 1) := by omega
      simp [h1, h2]

omit [Fintype F] in
theorem peIterate_apRules_one (ι : H →+* F) (I : APInstance H m)
    (p₀ : MvPolynomial (Fin m) F) :
    peIterate (apRules ι I) p₀ 1 = apRules ι I 0 p₀ := by
  rw [peIterate_succ _ _ (show 0 < m + 1 by omega)]
  rfl

omit [Fintype F] in
theorem peIterate_apRules_succ (ι : H →+* F) (I : APInstance H m)
    (p₀ : MvPolynomial (Fin m) F) {k : ℕ} (hk : k < m) :
    peIterate (apRules ι I) p₀ (k + 2)
      = zeroAmplifyRule (gridOf ι) (gridEnum ι) ⟨k, hk⟩
          (peIterate (apRules ι I) p₀ (k + 1)) := by
  rw [peIterate_succ _ _ (show k + 1 < m + 1 by omega)]
  rfl

/-- The chain of equivalences in the proof of Lemma 26: after `k` amplification rules the polynomial
vanishes on `𝔽^k × H^{m-k}` exactly when `p_1` vanishes on `H^m`. -/
theorem peIterate_apRules_vanishesOn_iff (ι : H →+* F) (I : APInstance H m)
    (hHF : Fintype.card H < Fintype.card F) (p₀ : MvPolynomial (Fin m) F) :
    ∀ k, k ≤ m →
      ((∀ x ∈ Fintype.piFinset (apGrid ι m k),
          MvPolynomial.eval x (peIterate (apRules ι I) p₀ (k + 1)) = 0)
        ↔ (∀ x ∈ Fintype.piFinset (apGrid ι m 0),
          MvPolynomial.eval x (peIterate (apRules ι I) p₀ 1) = 0)) := by
  intro k
  induction k with
  | zero => intro _; exact Iff.rfl
  | succ k ih =>
    intro hk
    have hk' : k < m := by omega
    rw [peIterate_apRules_succ ι I p₀ hk']
    have hcard : (gridOf ι).card < Fintype.card F := by simpa using hHF
    have hamp := zeroAmplifyRule_vanishesOn_iff (gridOf ι) (gridEnum ι) ⟨k, hk'⟩ hcard
      (apGrid ι m k) (apGrid_apply_self ι k hk') (peIterate (apRules ι I) p₀ (k + 1))
    rw [apGrid_update ι k hk'] at hamp
    exact hamp.trans (ih (by omega))

omit [Fintype F] in
/-- Degree accounting along the evolution: `R_1`
multiplies the degree by `c`, and each amplification adds at most `|H|`. -/
theorem totalDegree_peIterate_apRules_le (ι : H →+* F) (I : APInstance H m)
    (p₀ : MvPolynomial (Fin m) F) (hp : p₀.totalDegree ≤ m * Fintype.card H) :
    ∀ k, (peIterate (apRules ι I) p₀ (k + 1)).totalDegree
      ≤ I.psiDeg * (m * Fintype.card H) + k * Fintype.card H := by
  intro k
  induction k with
  | zero =>
    rw [peIterate_apRules_one, apRules_zero]
    simpa using totalDegree_ruleOne_le (c := I.psiDeg) (e := m * Fintype.card H)
      (apThat ι I) (apPsiHat ι I) (apRhoHat ι I) p₀
      (totalDegree_apPsiHat_le ι I) (totalDegree_apThat_le ι I) hp
  | succ k ih =>
    by_cases hk' : k < m
    · rw [peIterate_apRules_succ ι I p₀ hk']
      refine (totalDegree_zeroAmplifyRule_le _ _ _ _).trans ?_
      rw [card_gridOf]
      have hsucc : (k + 1) * Fintype.card H = k * Fintype.card H + Fintype.card H := by ring
      rw [hsucc, ← Nat.add_assoc]
      exact Nat.add_le_add_right ih _
    · have : peIterate (apRules ι I) p₀ (k + 2) = peIterate (apRules ι I) p₀ (k + 1) := by
        simp [peIterate, show ¬ (k + 1 < m + 1) by omega]
      rw [this]
      refine ih.trans ?_
      have : k * Fintype.card H ≤ (k + 1) * Fintype.card H :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- **Lemma 26**, in the corrected form of errata 2: the `PE` instance built
from an `AP_{m,h}` instance is accepted exactly when the `AP` instance is satisfiable *by an
`𝔽`-valued assignment*.  (The paper's `⟺ AP_{m,h}` is false as stated; see errata 2, and
`APInstance.acceptsOver_of_accepts` for the true half.) -/
theorem apInstance_reduces_to_pe (ι : H →+* F) (hm : 0 < m) (I : APInstance H m)
    (hq : (I.psiDeg + 1) * m * Fintype.card H < Fintype.card F) :
    (PEInstance.mk (apRules ι I)).Accepts (m * Fintype.card H) ↔ I.AcceptsOver ι := by
  classical
  have hHle : Fintype.card H ≤ (I.psiDeg + 1) * m * Fintype.card H :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hHF : Fintype.card H < Fintype.card F := lt_of_le_of_lt hHle hq
  constructor
  · rintro ⟨p₀, _, hzero⟩
    have hall : ∀ x ∈ Fintype.piFinset (apGrid ι m m),
        MvPolynomial.eval x (peIterate (apRules ι I) p₀ (m + 1)) = 0 := by
      intro x _
      show MvPolynomial.eval x (peIterate (apRules ι I) p₀ (m + 1)) = 0
      rw [hzero]
      simp
    have h0 := (peIterate_apRules_vanishesOn_iff ι I hHF p₀ m le_rfl).1 hall
    rw [apGrid_zero, peIterate_apRules_one] at h0
    exact ⟨_, (apRules_zero_vanishesOn_grid_iff ι I p₀).1 h0⟩
  · rintro ⟨A, hA⟩
    refine ⟨gridExtend ι A, (totalDegree_gridExtend_le ι A).trans
      (Nat.mul_le_mul_left m (Nat.sub_le _ _)), ?_⟩
    have hAeq :
        (fun y : Fin m → H => MvPolynomial.eval (fun i => ι (y i)) (gridExtend ι A)) = A := by
      funext y
      exact eval_gridExtend ι A y
    have h0 : ∀ x ∈ Fintype.piFinset (apGrid ι m 0),
        MvPolynomial.eval x (peIterate (apRules ι I) (gridExtend ι A) 1) = 0 := by
      rw [apGrid_zero, peIterate_apRules_one]
      refine (apRules_zero_vanishesOn_grid_iff ι I _).2 ?_
      rw [hAeq]
      exact hA
    have hall := (peIterate_apRules_vanishesOn_iff ι I hHF (gridExtend ι A) m le_rfl).2 h0
    rw [apGrid_self] at hall
    have hdeg : (peIterate (apRules ι I) (gridExtend ι A) (m + 1)).totalDegree
        < Fintype.card F := by
      refine lt_of_le_of_lt (totalDegree_peIterate_apRules_le ι I _
        ((totalDegree_gridExtend_le ι A).trans (Nat.mul_le_mul_left m (Nat.sub_le _ _))) m) ?_
      have : I.psiDeg * (m * Fintype.card H) + m * Fintype.card H
          = (I.psiDeg + 1) * m * Fintype.card H := by ring
      rw [this]
      exact hq
    exact eq_zero_of_forall_eval_eq_zero_of_totalDegree_lt _ hdeg
      (fun x => hall x (by simp))

end Lemma26

/-! ## Proposition 27 -/

section Prop27

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Schwartz's Lemma in the form Proposition 27's soundness uses it: two
polynomials whose difference has total degree at most `d` and which agree with probability
greater than `d/|𝔽|` are equal. -/
theorem eq_of_totalDegree_sub_le_of_eventProb_lt {d : ℕ} (a b : MvPolynomial (Fin m) F)
    (hdeg : (a - b).totalDegree ≤ d)
    (h : (d : ℝ) / (Fintype.card F : ℝ)
      < Probability.eventProb (fun x : Fin m → F =>
          MvPolynomial.eval x a = MvPolynomial.eval x b)) :
    a = b := by
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hev : (fun x : Fin m → F => MvPolynomial.eval x a = MvPolynomial.eval x b)
      = (fun x : Fin m → F => MvPolynomial.eval x (a - b) = 0) := by
    funext x
    simp [sub_eq_zero]
  rw [hev] at h
  exact absurd (PCP.mvPolynomial_zero_eventProb_le_degree_div_card (a - b) hsub hdeg)
    (not_le.mpr h)

/-- The `b = 0` case of `eq_of_totalDegree_sub_le_of_eventProb_lt`. -/
theorem eq_zero_of_totalDegree_le_of_eventProb_lt {d : ℕ} (a : MvPolynomial (Fin m) F)
    (hdeg : a.totalDegree ≤ d)
    (h : (d : ℝ) / (Fintype.card F : ℝ)
      < Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x a = 0)) :
    a = 0 :=
  eq_of_totalDegree_sub_le_of_eventProb_lt a 0 (by simpa using hdeg) (by simpa using h)

end Prop27

section Prop27AP

variable {H : Type*} [Field H] [Fintype H] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m : ℕ}

/-- **Proposition 27, Completeness**.

The degree bound stated here is `(c+1)·m·h`, not the paper's `c·m·h`: the amplification rules
add up to `|H|` to the total degree each time (`totalDegree_zeroAmplifyRule_le`), and nothing in
the construction keeps `p_2, …, p_{m+1}` at degree `c·m·h`.  See errata 5 in the module
docstring. -/
theorem prop27_completeness (ι : H →+* F) (hm : 0 < m) (I : APInstance H m)
    (hq : (I.psiDeg + 1) * m * Fintype.card H < Fintype.card F) (hI : I.Accepts) :
    ∃ p₀ : MvPolynomial (Fin m) F,
      p₀.totalDegree ≤ m * Fintype.card H ∧
      (∀ k ≤ m, (peIterate (apRules ι I) p₀ (k + 1)).totalDegree
        ≤ (I.psiDeg + 1) * m * Fintype.card H) ∧
      peIterate (apRules ι I) p₀ (m + 1) = 0 := by
  obtain ⟨p₀, hdeg, hzero⟩ :=
    (apInstance_reduces_to_pe ι hm I hq).2 (I.acceptsOver_of_accepts ι hI)
  refine ⟨p₀, hdeg, fun k hk => ?_, hzero⟩
  refine (totalDegree_peIterate_apRules_le ι I p₀ hdeg k).trans ?_
  have hkh : k * Fintype.card H ≤ m * Fintype.card H := Nat.mul_le_mul_right _ hk
  have hring : (I.psiDeg + 1) * m * Fintype.card H
      = I.psiDeg * (m * Fintype.card H) + m * Fintype.card H := by ring
  omega

omit [Fintype F] in
/-- The degree of `R_i^{p_{i-1}}` under the hypotheses of Proposition 27's soundness half: `R_1`
multiplies by `c`, every later rule adds `|H| ≤ m·h`. -/
theorem totalDegree_apRules_apply_le (ι : H →+* F) (hm : 0 < m) (I : APInstance H m)
    (p : ℕ → MvPolynomial (Fin m) F)
    (hp0 : (p 0).totalDegree ≤ m * Fintype.card H)
    (hpk : ∀ i : Fin (m + 1),
      (p ((i : ℕ) + 1)).totalDegree ≤ I.psiDeg * (m * Fintype.card H))
    (i : Fin (m + 1)) :
    (apRules ι I i (p (i : ℕ))).totalDegree ≤ (I.psiDeg + 1) * m * Fintype.card H := by
  have hring : (I.psiDeg + 1) * m * Fintype.card H
      = I.psiDeg * (m * Fintype.card H) + m * Fintype.card H := by ring
  have hmh : Fintype.card H ≤ m * Fintype.card H :=
    Nat.le_mul_of_pos_left _ hm
  refine Fin.cases ?_ ?_ i
  · have h := totalDegree_ruleOne_le (c := I.psiDeg) (e := m * Fintype.card H)
      (apThat ι I) (apPsiHat ι I) (apRhoHat ι I) (p 0)
      (totalDegree_apPsiHat_le ι I) (totalDegree_apThat_le ι I) hp0
    rw [show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, apRules_zero]
    omega
  · intro j
    rw [apRules_succ]
    have hval : ((j.succ : Fin (m + 1)) : ℕ) = (j : ℕ) + 1 := rfl
    rw [hval]
    have h := totalDegree_zeroAmplifyRule_le (gridOf ι) (gridEnum ι) j (p ((j : ℕ) + 1))
    rw [card_gridOf] at h
    have h2 := hpk j.castSucc
    rw [show ((j.castSucc : Fin (m + 1)) : ℕ) = (j : ℕ) from rfl] at h2
    omega

/-- **Proposition 27, Soundness**.

The candidate polynomials are indexed by `ℕ` (`p 0, …, p (m+1)`); the rule index `i : Fin (m+1)`
selects `R_{i+1}`, applied to `p i` and compared with `p (i+1)`.  The conclusion is the
`𝔽`-valued relaxation `AcceptsOver` — see errata 2. -/
theorem prop27_soundness (ι : H →+* F) (hm : 0 < m) (I : APInstance H m)
    (hq : (I.psiDeg + 1) * m * Fintype.card H < Fintype.card F)
    (p : ℕ → MvPolynomial (Fin m) F)
    (hp0 : (p 0).totalDegree ≤ m * Fintype.card H)
    (hpk : ∀ i : Fin (m + 1),
      (p ((i : ℕ) + 1)).totalDegree ≤ I.psiDeg * (m * Fintype.card H))
    (hstep : ∀ i : Fin (m + 1),
      (((I.psiDeg + 1) * m * Fintype.card H : ℕ) : ℝ) / (Fintype.card F : ℝ)
        < Probability.eventProb (fun x : Fin m → F =>
            MvPolynomial.eval x (p ((i : ℕ) + 1))
              = MvPolynomial.eval x (apRules ι I i (p (i : ℕ)))))
    (hzero : (((I.psiDeg + 1) * m * Fintype.card H : ℕ) : ℝ) / (Fintype.card F : ℝ)
        < Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x (p (m + 1)) = 0)) :
    I.AcceptsOver ι := by
  have hring : (I.psiDeg + 1) * m * Fintype.card H
      = I.psiDeg * (m * Fintype.card H) + m * Fintype.card H := by ring
  -- Step 1: every step is an exact identity of polynomials (Schwartz's Lemma).
  have hEq : ∀ i : Fin (m + 1), p ((i : ℕ) + 1) = apRules ι I i (p (i : ℕ)) := by
    intro i
    refine eq_of_totalDegree_sub_le_of_eventProb_lt _ _ ?_ (hstep i)
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    have h1 := hpk i
    have h2 := totalDegree_apRules_apply_le ι hm I p hp0 hpk i
    exact max_le (by omega) h2
  -- Step 2: the `p k` are exactly the evolution of `p 0`.
  have hchain : ∀ k, k ≤ m + 1 → p k = peIterate (apRules ι I) (p 0) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < m + 1 := by omega
      have := hEq ⟨k, hk'⟩
      rw [show ((⟨k, hk'⟩ : Fin (m + 1)) : ℕ) = k from rfl] at this
      rw [this, ih (by omega), peIterate_succ _ _ hk']
  -- Step 3: the final polynomial is identically zero.
  have hlast : p (m + 1) = 0 := by
    refine eq_zero_of_totalDegree_le_of_eventProb_lt _ ?_ hzero
    have := hpk (Fin.last m)
    rw [show ((Fin.last m : Fin (m + 1)) : ℕ) = m from rfl] at this
    omega
  -- Step 4: conclude via Lemma 26.
  refine (apInstance_reduces_to_pe ι hm I hq).1 ⟨p 0, hp0, ?_⟩
  show peIterate (apRules ι I) (p 0) (m + 1) = 0
  rw [← hchain (m + 1) le_rfl]
  exact hlast

end Prop27AP

end

end
end PCP.HarshaSudan
