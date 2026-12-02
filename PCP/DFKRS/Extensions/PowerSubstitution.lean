import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import PCP.DFKRS.Foundations
import PCP.DFKRS.Extensions.Basic

/-!
# Power-substitution extension (Proposition 4.19)

DFKRS Proposition 4.19. The *power-substitution* extension reduces the
*lower-degree* parameter `s(F)` of a domain (and hence of its LDF-reader)
by introducing auxiliary variables that bind powers `x^{b^j}`.

Concretely: given an LDF-reader on a domain `F` with parameters
`(d(F), s(F), r(F))`, the power-substitution extension produces a new
LDF-reader on a domain `F'` with parameters
`(d(F') = d(F) · t, s(F') = d(F) · t · (b - 1),
r(F') = r(F) / b^(t-1))`, where `b ≥ 2` is the substitution base and the
digit length `t` satisfies `s(F)+1 ≤ b^t`. The extension takes this side
condition explicitly; the floor logarithm `substRounds` alone need not satisfy it.

This file formalizes the concrete gluing, the lower-degree base-`b` encoding,
the upper-degree restriction, and the Definition 4.17 extension
object. Proposition 4.19 itself is represented by
`paperPowerSubstitutionExtension`.

The power-substitution is one of the two transforms (the other being
linearization, Proposition 4.20) that enable the CR LDF-reader iteration.
-/

namespace PCP.DFKRS
section
namespace Extensions

open scoped BigOperators

noncomputable section

/-! ### Power-substitution parameter map

Given a base `b ≥ 2` and a target lower-degree `s`, the power-substitution
uses `t` auxiliary variables binding `x^{b^j}` for `j = 0, ..., t-1`,
with the explicit digit-length condition `s+1 ≤ b^t` in the extension theorem. -/

/-- Floor-logarithm round parameter `Nat.log b (s+1)`. This value does not
by itself guarantee the encoding condition `s+1 ≤ b^t`. -/
def substRounds (b s : ℕ) : ℕ :=
  Nat.log b (s + 1)

/-- The new dimension after power-substitution: original dimension times the
number of substitution rounds. -/
def substDim (b s d : ℕ) : ℕ := d * substRounds b s

/-- The new lower-degree after power-substitution:
`d(G) = d(F)t` variables, each used with exponent at most `b-1`. -/
def substLowerDeg (b s d : ℕ) : ℕ := d * substRounds b s * (b - 1)

/-- The new upper-degree after power-substitution: `r(F) / b^(t-1)`, with
natural-number division standing in for the paper's suppressed floors. -/
def substUpperDeg (b s r : ℕ) : ℕ := r / b ^ (substRounds b s - 1)

/-! ### Basic identities for the parameter map -/

/-- `substRounds b 0 = 0` for any base — no rounds needed for lowerDeg = 0. -/
@[simp] theorem substRounds_zero (b : ℕ) : substRounds b 0 = 0 := by
  unfold substRounds
  simp

/-- `substDim` at `d = 0` is `0`. -/
@[simp] theorem substDim_zero_dim (b s : ℕ) : substDim b s 0 = 0 := by
  unfold substDim
  simp

/-- `substDim` at `lowerDeg = 0` is `0` regardless of dimension. -/
@[simp] theorem substDim_zero_lowerDeg (b d : ℕ) : substDim b 0 d = 0 := by
  unfold substDim
  simp

@[simp] theorem substLowerDeg_eq (b s d : ℕ) :
    substLowerDeg b s d = d * substRounds b s * (b - 1) := rfl

@[simp] theorem substUpperDeg_zero (b s : ℕ) : substUpperDeg b s 0 = 0 := by
  unfold substUpperDeg; simp

/-! ### Power-substitution gluing and the restriction property (Proposition 4.19)

The gluing map `φ : F^d → F^{d·t}` substitutes, for each original variable `xᵢ`
and power level `l < t`, the auxiliary coordinate `(i,l)` with `xᵢ^{bˡ}`. At the
polynomial level this is the family `powerSubstPoly`, each coordinate a monomial of
degree `≤ b^{t-1}`. Composing a feasible LDF `g` on the extension `G` (degree
`r(G)`) with this gluing yields a feasible LDF on `F` of degree `≤ r(G)·b^{t-1}` —
this is the *restriction property* with the parameter relation `r(F) = r(G)·b^{t-1}`
of Proposition 4.19. -/

/-- The power-substitution polynomial gluing: the auxiliary variable indexed by
`c : Fin (d·t)` (decoded as `(i, l)` via `finProdFinEquiv`) is glued to the
monomial `X_i ^ (b^l)`. -/
noncomputable def powerSubstPoly (F : Type*) [CommSemiring F] (d t b : ℕ)
    (c : Fin (d * t)) : MvPolynomial (Fin d) F :=
  MvPolynomial.X (finProdFinEquiv.symm c).1 ^ (b ^ ((finProdFinEquiv.symm c).2 : ℕ))

/-- The gluing evaluates as expected: `φ(x)_{(i,l)} = x_i^{b^l}`. -/
theorem powerSubstPoly_eval (F : Type*) [CommSemiring F] (d t b : ℕ)
    (c : Fin (d * t)) (x : Fin d → F) :
    MvPolynomial.eval x (powerSubstPoly F d t b c) =
    x (finProdFinEquiv.symm c).1 ^ (b ^ ((finProdFinEquiv.symm c).2 : ℕ)) := by
  unfold powerSubstPoly
  rw [map_pow, MvPolynomial.eval_X]

/-- Each gluing coordinate has total degree `≤ b^{t-1}` (the maximal power level). -/
theorem powerSubstPoly_totalDegree_le (F : Type*) [Field F] (d t b : ℕ) (hb : 1 ≤ b)
    (c : Fin (d * t)) :
    (powerSubstPoly F d t b c).totalDegree ≤ b ^ (t - 1) := by
  unfold powerSubstPoly
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, Nat.mul_one]
  refine Nat.pow_le_pow_right hb ?_
  have h := (finProdFinEquiv.symm c).2.isLt
  omega

/-- **Power-substitution restriction property** (Proposition 4.19). A feasible LDF
`g` on the extension `G` (degree `≤ rG`) restricts, via the gluing, to a feasible
LDF on `F` of degree `≤ rG · b^{t-1}`. The restriction is the composition `g ∘ φ`. -/
noncomputable def powerSubstRestrict {F : Type*} [Field F] {d t b rG : ℕ} (hb : 1 ≤ b)
    (g : LDF F (d * t) rG) : LDF F d (rG * b ^ (t - 1)) :=
  g.comp (powerSubstPoly F d t b) (powerSubstPoly_totalDegree_le F d t b hb)

/-- The restriction `g ∘ φ` evaluated at `x` is `g` evaluated at the glued point
`φ(x)`. Combined with `powerSubstPoly_eval`, this realizes `(g ∘ φ)(x) = g(x₁,
x₁^b, …, x_d^{b^{t-1}})`. -/
theorem powerSubstRestrict_eval {F : Type*} [Field F] {d t b rG : ℕ} (hb : 1 ≤ b)
    (g : LDF F (d * t) rG) (x : Fin d → F) :
    (powerSubstRestrict hb g).eval x =
    g.eval (fun c => MvPolynomial.eval x (powerSubstPoly F d t b c)) :=
  LDF.comp_eval _ _ _ x

/-! ### A level-zero feasible extension for the pullback reader

The power-substitution gluing includes the level-`0` coordinate `X_i^{b^0} = X_i`, so
the level-`0` embedding `i ↦ (i, 0)` provides a valid feasible-level encoding for
the stronger `Domain.Extension` interface used by the pullback reader.
This is not the paper's degree-reducing Proposition 4.19 object; the
Definition 4.17 extension of Proposition 4.19 is `paperPowerSubstitutionExtension`
below. -/

/-- The point-level power-substitution gluing `φ(x)_{(i,l)} = x_i^{b^l}`. -/
noncomputable def powerSubstGluingPoint (F : Type*) [CommSemiring F] (d t b : ℕ) :
    (Fin d → F) → (Fin (d * t) → F) :=
  fun x c => MvPolynomial.eval x (powerSubstPoly F d t b c)

theorem powerSubstGluingPoint_apply (F : Type*) [CommSemiring F] (d t b : ℕ)
    (x : Fin d → F) (c : Fin (d * t)) :
    powerSubstGluingPoint F d t b x c = MvPolynomial.eval x (powerSubstPoly F d t b c) := rfl

/-- The level-`0` variable embedding `i ↦ (i, 0)` into `Fin (d·t)`. -/
def levelZeroEmb (d t : ℕ) (ht : 0 < t) : Fin d → Fin (d * t) :=
  fun i => finProdFinEquiv (i, ⟨0, ht⟩)

/-- The gluing at a level-`0` index recovers the original coordinate: `φ(x)_{(i,0)} = x_i`. -/
theorem powerSubstGluingPoint_levelZero (F : Type*) [CommSemiring F] (d t b : ℕ)
    (ht : 0 < t) (x : Fin d → F) (i : Fin d) :
    powerSubstGluingPoint F d t b x (levelZeroEmb d t ht i) = x i := by
  rw [powerSubstGluingPoint_apply, powerSubstPoly]
  simp only [levelZeroEmb, Equiv.symm_apply_apply, pow_zero, pow_one,
    MvPolynomial.eval_X]

/-- The power-substitution gluing is injective when `1 ≤ t` (the level-`0` coordinates
recover every `x_i`). -/
theorem powerSubstGluingPoint_injective (F : Type*) [CommSemiring F] (d t b : ℕ)
    (ht : 0 < t) : Function.Injective (powerSubstGluingPoint F d t b) := by
  intro x x' hxx'
  funext i
  rw [← powerSubstGluingPoint_levelZero F d t b ht x i,
      ← powerSubstGluingPoint_levelZero F d t b ht x' i, hxx']

variable {F : Type*}

/-! ### Paper power-substitution encoding monomials

The level-zero embedding above is enough for the feasible-level
`Domain.Extension` interface, but it is not the degree-reducing encoding of
Proposition 4.19. The next lemmas formalize the paper's substitution:
given base-`b` digits of an exponent, replace `u_i^j` by the monomial in the
auxiliary variables `v_(i,l)` whose exponents are those digits. -/

/-- The `l`-level substituted variable for original coordinate `i`. -/
def powerSubstIndex (d t : ℕ) (i : Fin d) (l : Fin t) : Fin (d * t) :=
  finProdFinEquiv (i, l)

/-- At level `l`, the gluing reads `x_i^(b^l)`. -/
theorem powerSubstGluingPoint_level (F : Type*) [CommSemiring F] (d t b : ℕ)
    (x : Fin d → F) (i : Fin d) (l : Fin t) :
    powerSubstGluingPoint F d t b x (powerSubstIndex d t i l) =
      x i ^ (b ^ (l : ℕ)) := by
  rw [powerSubstGluingPoint_apply, powerSubstPoly]
  simp [powerSubstIndex]

/-- The substituted monomial for one original variable with digit tuple `e`. -/
noncomputable def powerSubstOneVarMonomial [CommSemiring F] (d t : ℕ)
    (i : Fin d) (e : Fin t → ℕ) : MvPolynomial (Fin (d * t)) F :=
  ∏ l : Fin t, MvPolynomial.X (powerSubstIndex d t i l) ^ e l

/-- Evaluating a one-variable substituted monomial through the power gluing
recovers the corresponding original power. -/
theorem powerSubstOneVarMonomial_eval [CommSemiring F] (d t b : ℕ)
    (x : Fin d → F) (i : Fin d) (e : Fin t → ℕ) :
    MvPolynomial.eval (powerSubstGluingPoint F d t b x)
        (powerSubstOneVarMonomial (F := F) d t i e) =
      x i ^ (∑ l : Fin t, e l * b ^ (l : ℕ)) := by
  rw [powerSubstOneVarMonomial, MvPolynomial.eval_prod]
  calc ∏ l : Fin t, MvPolynomial.eval (powerSubstGluingPoint F d t b x)
          (MvPolynomial.X (powerSubstIndex d t i l) ^ e l)
      = ∏ l : Fin t, (x i ^ b ^ (l : ℕ)) ^ e l := by
        refine Finset.prod_congr rfl ?_
        intro l _
        rw [map_pow, MvPolynomial.eval_X, powerSubstGluingPoint_level]
    _ = x i ^ (∑ l : Fin t, e l * b ^ (l : ℕ)) := by
        rw [← pow_eq_prod_pow_pow]

/-- If each base-`b` digit is at most `b-1`, the one-variable substituted
monomial has degree at most `t(b-1)`. -/
theorem powerSubstOneVarMonomial_totalDegree_le [Field F] (d t b : ℕ)
    (i : Fin d) (e : Fin t → ℕ) (he : ∀ l, e l ≤ b - 1) :
    (powerSubstOneVarMonomial (F := F) d t i e).totalDegree ≤ t * (b - 1) := by
  unfold powerSubstOneVarMonomial
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ l : Fin t, (MvPolynomial.X (powerSubstIndex d t i l) ^ e l :
        MvPolynomial (Fin (d * t)) F).totalDegree
      ≤ ∑ l : Fin t, e l := by
        refine Finset.sum_le_sum ?_
        intro l _
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        rw [MvPolynomial.totalDegree_X, Nat.mul_one]
    _ ≤ t * (b - 1) := sum_digits_le_card_mul e he

/-- The substituted monomial for a multivariate monomial, with one digit tuple
for each original coordinate. -/
noncomputable def powerSubstMonomial [CommSemiring F] (d t : ℕ)
    (E : Fin d → Fin t → ℕ) : MvPolynomial (Fin (d * t)) F :=
  ∏ i : Fin d, powerSubstOneVarMonomial (F := F) d t i (E i)

/-- Evaluating a substituted multivariate monomial through the power gluing
recovers the original monomial whose exponents are represented by the supplied
base-`b` digit tuples. -/
theorem powerSubstMonomial_eval [CommSemiring F] (d t b : ℕ)
    (x : Fin d → F) (E : Fin d → Fin t → ℕ) :
    MvPolynomial.eval (powerSubstGluingPoint F d t b x)
        (powerSubstMonomial (F := F) d t E) =
      ∏ i : Fin d, x i ^ (∑ l : Fin t, E i l * b ^ (l : ℕ)) := by
  rw [powerSubstMonomial, MvPolynomial.eval_prod]
  exact Finset.prod_congr rfl
    (fun i _ => powerSubstOneVarMonomial_eval d t b x i (E i))

/-- The degree bound for a substituted multivariate monomial in Proposition
4.19: each original coordinate contributes at most `t(b-1)`, hence the total
degree is at most `d·t·(b-1)`. -/
theorem powerSubstMonomial_totalDegree_le [Field F] (d t b : ℕ)
    (E : Fin d → Fin t → ℕ) (hE : ∀ i l, E i l ≤ b - 1) :
    (powerSubstMonomial (F := F) d t E).totalDegree ≤ d * t * (b - 1) := by
  unfold powerSubstMonomial
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin d, (powerSubstOneVarMonomial (F := F) d t i (E i)).totalDegree
      ≤ ∑ _i : Fin d, t * (b - 1) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact powerSubstOneVarMonomial_totalDegree_le d t b i (E i) (hE i)
    _ = d * t * (b - 1) := by
        simp [Nat.mul_assoc]

/-- A substituted monomial whose digit tuples represent exponent vector `m`
evaluates to the expected original monomial product. -/
theorem powerSubstMonomial_eval_of_digits [CommSemiring F] (d t b : ℕ)
    (x : Fin d → F) (m : Fin d →₀ ℕ) (E : Fin d → Fin t → ℕ)
    (hE : ∀ i, m i = ∑ l : Fin t, E i l * b ^ (l : ℕ)) :
    MvPolynomial.eval (powerSubstGluingPoint F d t b x)
        (powerSubstMonomial (F := F) d t E) =
      ∏ i : Fin d, x i ^ m i := by
  rw [powerSubstMonomial_eval]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [hE i]

/-- The substituted monomial evaluates to the original `MvPolynomial.monomial`
when the digit tuples represent its exponent vector. -/
theorem powerSubstMonomial_eval_monomial_of_digits [CommSemiring F] (d t b : ℕ)
    (x : Fin d → F) (m : Fin d →₀ ℕ) (E : Fin d → Fin t → ℕ)
    (hE : ∀ i, m i = ∑ l : Fin t, E i l * b ^ (l : ℕ)) :
    MvPolynomial.eval (powerSubstGluingPoint F d t b x)
        (powerSubstMonomial (F := F) d t E) =
      MvPolynomial.eval x (MvPolynomial.monomial m (1 : F)) := by
  rw [powerSubstMonomial_eval_of_digits d t b x m E hE,
    MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  have hsupp :
      (∏ i ∈ m.support, x i ^ m i) = ∏ i : Fin d, x i ^ m i := by
    refine Finset.prod_subset (Finset.subset_univ m.support) ?_
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  exact hsupp.symm

/-- Coefficient-wise power-substitution of a polynomial, assuming a digit tuple
has been chosen for every support monomial. -/
noncomputable def powerSubstEncodePoly [CommSemiring F] {d t : ℕ}
    (f : MvPolynomial (Fin d) F)
    (E : (Fin d →₀ ℕ) → Fin d → Fin t → ℕ) : MvPolynomial (Fin (d * t)) F :=
  ∑ m ∈ f.support, MvPolynomial.C ((f).coeff (m)) *
    powerSubstMonomial (F := F) d t (E m)

/-- The coefficient-wise substituted polynomial evaluates to the original
polynomial whenever the chosen digit tuples represent each support exponent. -/
theorem powerSubstEncodePoly_eval [CommSemiring F] {d t : ℕ} (b : ℕ)
    (f : MvPolynomial (Fin d) F)
    (E : (Fin d →₀ ℕ) → Fin d → Fin t → ℕ)
    (hE : ∀ m, m ∈ f.support →
      ∀ i, m i = ∑ l : Fin t, E m i l * b ^ (l : ℕ))
    (x : Fin d → F) :
    MvPolynomial.eval (powerSubstGluingPoint F d t b x)
        (powerSubstEncodePoly (F := F) f E) =
      MvPolynomial.eval x f := by
  rw [powerSubstEncodePoly, MvPolynomial.eval_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl ?_
  intro m hm
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C,
    powerSubstMonomial_eval_monomial_of_digits d t b x m (E m) (hE m hm),
    MvPolynomial.eval_monomial, one_mul, Finsupp.prod]

/-- Degree bound for the coefficient-wise substituted polynomial. This is the
algebraic core of Proposition 4.19's lower-degree computation. -/
theorem powerSubstEncodePoly_totalDegree_le [Field F] {d t : ℕ} (b : ℕ)
    (f : MvPolynomial (Fin d) F)
    (E : (Fin d →₀ ℕ) → Fin d → Fin t → ℕ)
    (hE : ∀ m, m ∈ f.support → ∀ i l, E m i l ≤ b - 1) :
    (powerSubstEncodePoly (F := F) f E).totalDegree ≤ d * t * (b - 1) := by
  unfold powerSubstEncodePoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro m hm
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact powerSubstMonomial_totalDegree_le d t b (E m) (hE m hm)

/-- LDF form of the paper power-substitution encoding, with explicit digit
tuples for the support monomials. -/
noncomputable def powerSubstEncodeFromDigits [Field F] {d t s b : ℕ}
    (f : LDF F d s)
    (E : (Fin d →₀ ℕ) → Fin d → Fin t → ℕ)
    (hE_bound : ∀ m, m ∈ f.poly.support → ∀ i l, E m i l ≤ b - 1) :
    LDF F (d * t) (d * t * (b - 1)) where
  poly := powerSubstEncodePoly (F := F) f.poly E
  total_degree_le := powerSubstEncodePoly_totalDegree_le b f.poly E hE_bound

/-- Evaluation identity for the LDF power-substitution encoding. -/
theorem powerSubstEncodeFromDigits_eval [Field F] {d t s b : ℕ}
    (f : LDF F d s)
    (E : (Fin d →₀ ℕ) → Fin d → Fin t → ℕ)
    (hE_bound : ∀ m, m ∈ f.poly.support → ∀ i l, E m i l ≤ b - 1)
    (hE : ∀ m, m ∈ f.poly.support →
      ∀ i, m i = ∑ l : Fin t, E m i l * b ^ (l : ℕ))
    (x : Fin d → F) :
    (powerSubstEncodeFromDigits (F := F) f E hE_bound).eval
        (powerSubstGluingPoint F d t b x) = f.eval x := by
  rw [LDF.eval, powerSubstEncodeFromDigits, LDF.eval]
  exact powerSubstEncodePoly_eval b f.poly E hE x

/-! ### Canonical base-`b` digits for Proposition 4.19

The preceding encoding accepts an explicit digit tuple for every support
monomial. Proposition 4.19 chooses these tuples canonically from the base-`b`
expansion of each exponent, using the paper hypothesis `s + 1 ≤ b^t`. -/

theorem finsupp_apply_le_degree {α : Type*} [DecidableEq α] (m : α →₀ ℕ) (i : α) :
    m i ≤ Finsupp.degree m := by
  rw [Finsupp.degree_apply]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

/-- The `l`-th canonical base-`b` digit of `j`, padded to length `t`. -/
def powerSubstCanonicalDigit (b t j : ℕ) (l : Fin t) : ℕ :=
  (Nat.digitsAppend b t j).getD (l : ℕ) 0

theorem powerSubstCanonicalDigit_le (b t j : ℕ) (hb : 2 ≤ b) (hj : j < b ^ t)
    (l : Fin t) :
    powerSubstCanonicalDigit b t j l ≤ b - 1 := by
  have hb1 : 1 < b := by omega
  have hlen := Nat.length_digitsAppend (n := j) hb1 t hj
  have hlt : (l : ℕ) < (Nat.digitsAppend b t j).length := by
    rw [hlen]
    exact l.isLt
  rw [powerSubstCanonicalDigit, List.getD_eq_getElem (l := Nat.digitsAppend b t j)
    (d := 0) hlt]
  have hmem : (Nat.digitsAppend b t j)[(l : ℕ)] ∈ Nat.digitsAppend b t j :=
    List.getElem_mem _
  have hltb : (Nat.digitsAppend b t j)[(l : ℕ)] < b :=
    Nat.lt_of_mem_digitsAppend (n := j) hb1 t _ hmem
  omega

theorem list_sum_mapIdx_eq_fin_sum (L : List ℕ) (b : ℕ) :
    (L.mapIdx fun i a => a * b ^ i).sum =
      ∑ l : Fin L.length, L.getD (l : ℕ) 0 * b ^ (l : ℕ) := by
  rw [List.mapIdx_eq_ofFn]
  simp [List.sum_ofFn]

theorem powerSubstCanonicalDigit_expansion (b t j : ℕ) (hb : 2 ≤ b)
    (hj : j < b ^ t) :
    j = ∑ l : Fin t, powerSubstCanonicalDigit b t j l * b ^ (l : ℕ) := by
  have hb1 : 1 < b := by omega
  have hofDigits :
      Nat.ofDigits b (Nat.digitsAppend b t j) = j :=
    (Nat.setInvOn_digitsAppend_ofDigits hb1 t).2 hj
  calc
    j = Nat.ofDigits b (Nat.digitsAppend b t j) := hofDigits.symm
    _ = (List.mapIdx (fun i a => a * b ^ i) (Nat.digitsAppend b t j)).sum := by
      rw [Nat.ofDigits_eq_sum_mapIdx]
    _ = ∑ l : Fin (Nat.digitsAppend b t j).length,
        (Nat.digitsAppend b t j).getD (l : ℕ) 0 * b ^ (l : ℕ) := by
      rw [list_sum_mapIdx_eq_fin_sum]
    _ = ∑ l : Fin t, powerSubstCanonicalDigit b t j l * b ^ (l : ℕ) := by
      rw [Nat.length_digitsAppend (n := j) hb1 t hj]
      rfl

theorem supportExponent_lt_powerSubstBase [Field F] {d t s b : ℕ}
    (f : LDF F d s) (ht : s + 1 ≤ b ^ t)
    {m : Fin d →₀ ℕ} (hm : m ∈ f.poly.support) (i : Fin d) :
    m i < b ^ t := by
  have hmi_le_s : m i ≤ s := by
    calc m i ≤ Finsupp.degree m := finsupp_apply_le_degree m i
      _ ≤ f.poly.totalDegree := by
        rw [Finsupp.degree_apply]
        calc ∑ i ∈ m.support, m i = m.sum (fun _ e => e) := rfl
          _ ≤ f.poly.totalDegree := MvPolynomial.le_totalDegree hm
      _ ≤ s := f.total_degree_le
  omega

/-- The canonical paper power-substitution encoder: each exponent is expanded
in padded base-`b` digits of length `t`. -/
noncomputable def powerSubstEncodeCanonical [Field F] {d t s b : ℕ}
    (hb : 2 ≤ b) (ht : s + 1 ≤ b ^ t) (f : LDF F d s) :
    LDF F (d * t) (d * t * (b - 1)) :=
  powerSubstEncodeFromDigits (F := F) f
    (fun m i l => powerSubstCanonicalDigit b t (m i) l)
    (by
      intro m hm i l
      exact powerSubstCanonicalDigit_le b t (m i) hb
        (supportExponent_lt_powerSubstBase f ht hm i) l)

theorem powerSubstEncodeCanonical_eval [Field F] {d t s b : ℕ}
    (hb : 2 ≤ b) (ht : s + 1 ≤ b ^ t) (f : LDF F d s)
    (x : Fin d → F) :
    (powerSubstEncodeCanonical (F := F) hb ht f).eval
        (powerSubstGluingPoint F d t b x) = f.eval x := by
  exact powerSubstEncodeFromDigits_eval (F := F) f
    (fun m i l => powerSubstCanonicalDigit b t (m i) l)
    (by
      intro m hm i l
      exact powerSubstCanonicalDigit_le b t (m i) hb
        (supportExponent_lt_powerSubstBase f ht hm i) l)
    (by
      intro m hm i
      exact powerSubstCanonicalDigit_expansion b t (m i) hb
        (supportExponent_lt_powerSubstBase f ht hm i))
    x

/-- Proposition 4.19, extension-property algebraic core: under `s+1 ≤ b^t`,
every degree-`≤ s` polynomial has a degree-`≤ d·t·(b-1)` power-substituted
encoding that agrees with it through the gluing map. -/
theorem paperPowerSubstitution_extension_property [Field F] {d t s b : ℕ}
    (hb : 2 ≤ b) (ht : s + 1 ≤ b ^ t) (f : LDF F d s) :
    ∃ g : LDF F (d * t) (d * t * (b - 1)),
      ∀ x : Fin d → F, g.eval (powerSubstGluingPoint F d t b x) = f.eval x :=
  ⟨powerSubstEncodeCanonical hb ht f, powerSubstEncodeCanonical_eval hb ht f⟩

/-- Proposition 4.19, restriction-property algebraic core: every feasible
output polynomial of degree `≤ r / b^(t-1)` restricts along the power gluing to
an input polynomial of degree `≤ r`. This is the paper's calculation
`deg(g ∘ φ) ≤ r(G) · b^(t-1) ≤ r(F)`. -/
theorem paperPowerSubstitution_restriction_property [Field F] {d t r b : ℕ}
    (hb : 2 ≤ b) (g : LDF F (d * t) (r / b ^ (t - 1))) :
    ∃ f : LDF F d r,
      ∀ x : Fin d → F, f.eval x = g.eval (powerSubstGluingPoint F d t b x) := by
  refine ⟨LDF.ofLE (Nat.div_mul_le_self r (b ^ (t - 1)))
    (powerSubstRestrict (F := F) (d := d) (t := t) (b := b)
      (rG := r / b ^ (t - 1)) (by omega) g), ?_⟩
  intro x
  rw [LDF.ofLE_eval, powerSubstRestrict_eval]
  rfl

/-- **Proposition 4.19, the extension object.** Given the digit-length
condition `s(F)+1 ≤ b^t` and the gap condition
`d(F)·t·(b-1) ≤ r(F)/b^(t-1)`, power-substitution is a Definition 4.17
extension in the paper's asymmetric sense: good lower-degree assignments extend
via canonical base-`b` digit substitution, and feasible output assignments
restrict by composition with the gluing map. -/
noncomputable def paperPowerSubstitutionExtension [Field F] [Fintype F] [DecidableEq F]
    (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1)) :
    Domain.PaperExtension F where
  dom_in := D
  dom_out :=
    { dim := D.dim * t
      lowerDeg := D.dim * t * (b - 1)
      upperDeg := D.upperDeg / b ^ (t - 1)
      param := Finset.univ
      lower_le_upper := hgap
      param_nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩ }
  gluing := powerSubstGluingPoint F D.dim t b
  gluing_mem := fun {x} _ => Finset.mem_univ _
  gluing_injOn := (powerSubstGluingPoint_injective F D.dim t b ht_pos).injOn
  encodeGood := fun f => powerSubstEncodeCanonical hb ht_digits f
  encodeGood_spec := fun f {x} _ => powerSubstEncodeCanonical_eval hb ht_digits f x
  restrictFeasible := fun g =>
    LDF.ofLE (Nat.div_mul_le_self D.upperDeg (b ^ (t - 1)))
      (powerSubstRestrict (F := F) (d := D.dim) (t := t) (b := b)
        (rG := D.upperDeg / b ^ (t - 1)) (by omega) g)
  restrictFeasible_spec := by
    intro g x _
    rw [LDF.ofLE_eval, powerSubstRestrict_eval]
    rfl

/-- The paper power-substitution extension produces a full output
domain. This is the parameter-set fact needed before the following SP
composition round in §4.5. -/
@[simp] theorem paperPowerSubstitutionExtension_dom_out_param [Field F] [Fintype F]
    [DecidableEq F] (D : Domain F) (b t : ℕ) (hb : 2 ≤ b) (ht_pos : 0 < t)
    (ht_digits : D.lowerDeg + 1 ≤ b ^ t)
    (hgap : D.dim * t * (b - 1) ≤ D.upperDeg / b ^ (t - 1)) :
    (paperPowerSubstitutionExtension D b t hb ht_pos ht_digits hgap).dom_out.param =
      Finset.univ := rfl

/-- The level-`0` encoding: embed a feasible LDF on `F` into the first-level variables
of the substituted domain. Its composition with the gluing is the identity, since
`φ` sends level-`0` variables to `X_i`. -/
noncomputable def powerSubstEncode [CommSemiring F] {d r : ℕ} (t : ℕ) (ht : 0 < t)
    (f : LDF F d r) : LDF F (d * t) r :=
  ⟨MvPolynomial.rename (levelZeroEmb d t ht) f.poly,
   (MvPolynomial.totalDegree_rename_le _ _).trans f.total_degree_le⟩

theorem powerSubstEncode_eval [CommSemiring F] {d r : ℕ} (t b : ℕ) (ht : 0 < t)
    (f : LDF F d r) (x : Fin d → F) :
    (powerSubstEncode t ht f).eval (powerSubstGluingPoint F d t b x) = f.eval x := by
  classical
  show MvPolynomial.eval (powerSubstGluingPoint F d t b x)
      (MvPolynomial.rename (levelZeroEmb d t ht) f.poly) = MvPolynomial.eval x f.poly
  have h1 : MvPolynomial.eval (powerSubstGluingPoint F d t b x)
        (MvPolynomial.rename (levelZeroEmb d t ht) f.poly) =
      MvPolynomial.aeval (powerSubstGluingPoint F d t b x)
        (MvPolynomial.rename (levelZeroEmb d t ht) f.poly) :=
    (congrFun (MvPolynomial.aeval_eq_eval _) _).symm
  rw [h1, MvPolynomial.aeval_rename]
  have hcomp : (powerSubstGluingPoint F d t b x) ∘ (levelZeroEmb d t ht) = x := by
    funext i
    exact powerSubstGluingPoint_levelZero F d t b ht x i
  rw [hcomp]
  exact congrFun (MvPolynomial.aeval_eq_eval x) f.poly

variable [CommSemiring F] [DecidableEq F]

/-- Level-zero `Domain.Extension` for the feasible-level pullback reader.
For `1 ≤ t`, the power gluing and level-`0` encoding form a
`Domain.Extension`: `dom_out` has dimension `d·t`, the gluing is the power map,
and the encoding satisfies `g ∘ φ = f`. It keeps the old upper
degree rather than the paper's reduced `r/b^(t-1)`. -/
noncomputable def powerSubstitutionExtension (D : Domain F) (t b : ℕ) (ht : 0 < t) :
    Domain.Extension F where
  dom_in := D
  dom_out :=
    { dim := D.dim * t
      lowerDeg := 0
      upperDeg := D.upperDeg
      param := D.param.image (powerSubstGluingPoint F D.dim t b)
      lower_le_upper := Nat.zero_le _
      param_nonempty := D.param_nonempty.image _ }
  gluing := powerSubstGluingPoint F D.dim t b
  param_image := rfl
  gluing_injOn := (powerSubstGluingPoint_injective F D.dim t b ht).injOn
  encode := powerSubstEncode t ht
  encode_spec := fun f _ _ => powerSubstEncode_eval t b ht f _

/-- Soundness preservation for the level-zero power-gluing `Domain.Extension`.
This is a Proposition 4.18 pullback fact for the feasible-level interface; the
degree-reducing Proposition 4.19 extension is
`paperPowerSubstitutionExtension`. -/
theorem powerSubstitution_preserves_soundness (D : Domain F) (t b : ℕ) (ht : 0 < t)
    {Rand : Type*} [Fintype Rand] (reader_in : D.LDFReader Rand) (ρ ε : ℝ)
    (h_in : D.Reader_isSound reader_in ρ ε) :
    (powerSubstitutionExtension D t b ht).dom_out.Reader_isSound
      ((powerSubstitutionExtension D t b ht).readerPullback reader_in) ρ ε :=
  (powerSubstitutionExtension D t b ht).preserves_soundness reader_in ρ ε h_in

/-! ### Power-substitution output data

Given an input LDF-reader, the power-substitution produces a new LDF-reader
with the parameter promises above. The concrete soundness-preserving extension
available in this file is `powerSubstitutionExtension`, with preservation
theorem `powerSubstitution_preserves_soundness`.
-/

variable {F : Type*}

/-- The output of applying power-substitution to an input domain. Records
the parameter promises. -/
structure PowerSubstitutionOutput (F : Type*) [CommSemiring F] [DecidableEq F]
    (D_in : Domain F) (b : ℕ) where
  /-- The new domain after the substitution. -/
  D_out : Domain F
  /-- Dimension blow-up: `dim(D_out) ≤ dim(D_in) · t` where `t = log_b(s+1)`. -/
  dim_le : D_out.dim ≤ substDim b D_in.lowerDeg D_in.dim
  /-- New lower-degree: bounded by `d(F)·t·(b-1)`. -/
  lower_deg_le : D_out.lowerDeg ≤ substLowerDeg b D_in.lowerDeg D_in.dim
  /-- New upper-degree: bounded by `r(F)/b^(t-1)`. -/
  upper_deg_le : D_out.upperDeg ≤ substUpperDeg b D_in.lowerDeg D_in.upperDeg

end

end Extensions
end
end PCP.DFKRS
