import PCP.RazSafra.Claim3
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Raz–Safra 1997 — leading-form degree descent for the total-degree `≤ r` reconstruction

The reconstruction in RS97 (Raz–Safra) Lemma 4 must produce a global polynomial of
**total degree `≤ r`**, whereas interpolating along axis lines only bounds each variable's
degree, giving total degree `≤ d·r`. Reconstructing from the *plane* restrictions, which are
bivariate of degree `≤ r`, gives the bound `r` because of the **leading-form degree-descent**
principle:

> A polynomial whose restriction to a line, in a direction where its leading
> homogeneous form does not vanish, has degree `≤ r` must itself have total
> degree `≤ r`.

Since (i) the leading homogeneous form of a nonzero polynomial is nonzero, and
(ii) a nonzero form vanishes on only a `(deg/|F|)` fraction of directions
(Schwartz–Zippel), the planes of a large clique supply a line in a
leading-form-nonvanishing direction whose restriction has degree `≤ r`, forcing
the total degree down to `r`.

This file proves (i) (`homogeneousComponent_totalDegree_ne_zero`), the identity
`restrictToLine_coeff_totalDegree` (the top coefficient of a line restriction is the leading
form at the line direction), and the descent lemma
`totalDegree_le_of_restrictToLine_natDegree_le`. The counting step (ii) is in
`PCP.RazSafra.Lemma4.LeadingForms`.
-/

namespace PCP.RazSafra
section

open scoped BigOperators

noncomputable section

/-! ### The leading homogeneous form of a nonzero polynomial is nonzero -/

variable {σ : Type*} {R : Type*} [CommSemiring R]

/--
**The leading homogeneous component is nonzero.**

For a nonzero multivariate polynomial `φ`, the homogeneous component of degree
`φ.totalDegree` — its *leading form* — is nonzero.  (A monomial of maximal degree
lies in the support, and its coefficient survives into that homogeneous
component.)
-/
theorem homogeneousComponent_totalDegree_ne_zero
    {φ : MvPolynomial σ R} (hφ : φ ≠ 0) :
    MvPolynomial.homogeneousComponent φ.totalDegree φ ≠ 0 := by
  -- A monomial `d ∈ support` achieves the total degree.
  have hsup : φ.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨d, hd, hdeg⟩ :=
    Finset.exists_mem_eq_sup φ.support hsup (fun s => Finsupp.degree s)
  -- `totalDegree φ = sup of degrees over the support`, hence `= degree d`.
  have htot : φ.totalDegree = Finsupp.degree d := by
    rw [MvPolynomial.totalDegree]
    exact hdeg
  intro hzero
  -- The `d`-coefficient of the leading component equals `coeff d φ ≠ 0`.
  have hcoeff :
      ((MvPolynomial.homogeneousComponent φ.totalDegree φ)).coeff (d)
        = (φ).coeff (d) := by
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left htot.symm]
  rw [hzero, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd) hcoeff.symm

end

/-! ### Leading-form degree descent

The key identity is the *substitution-coefficient identity*:
the coefficient of `X^(g.totalDegree)` in the line-restriction
`restrictToLine g ℓ` equals the **leading form** `homogeneousComponent
g.totalDegree g` evaluated at the line *direction* `ℓ.dir`. Only degree-`D`
monomials of `g` can reach `X^D`, and each contributes `c_m · ∏ (dir i)^{m_i}`,
which is `eval ℓ.dir` of that monomial's image in the leading form.

Given this identity, a line whose restriction has degree `≤ r` *and* whose
direction does not annihilate the leading form forces `g.totalDegree ≤ r`: the
leading coefficient is nonzero, so `natDegree (restrictToLine g ℓ) = g.totalDegree`.
-/

section Descent

open Polynomial (C X)
open scoped BigOperators

/-! #### A coefficient-of-product identity

For a finite product of univariate polynomials, the coefficient at the *sum* of
per-factor degree bounds equals the product of the per-factor top coefficients.
This is the convolution computation behind extracting the leading term. -/

/--
**Top coefficient of a finite product.**  If `natDegree (f i) ≤ deg i` for each
`i ∈ s`, then the coefficient of `∏ i ∈ s, f i` at degree `∑ i ∈ s, deg i` is the
product of the coefficients `coeff (f i) (deg i)`.
-/
lemma coeff_prod_sum_eq_prod_coeff {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (deg : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ deg i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, deg i) = ∏ i ∈ s, (f i).coeff (deg i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons]
    have hfa : (f a).natDegree ≤ deg a := h a (Finset.mem_cons_self a s)
    have hprod : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, deg i := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      exact Finset.sum_le_sum (fun i hi => h i (Finset.mem_cons_of_mem hi))
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hfa hprod]
    rw [ih (fun i hi => h i (Finset.mem_cons_of_mem hi))]

/--
**Top coefficient of a power of a coordinate substitution.**  The coefficient of
`(coordPoly ℓ i)^k` at degree `k` is `(ℓ.dir i)^k`.  (The substitution polynomial
`C(base) + C(dir)·X` has `coeff 1 = dir`; raising to the `k`-th power and reading
off `X^k` gives `dir^k`.)
-/
lemma coordPoly_pow_coeff {F : Type*} [CommRing F] {d : ℕ}
    (ℓ : AffLine F d) (i : Fin d) (k : ℕ) :
    ((ℓ.coordPoly i) ^ k).coeff k = (ℓ.dir i) ^ k := by
  have h : ∀ j ∈ (Finset.range k), (ℓ.coordPoly i).natDegree ≤ 1 :=
    fun j _ => ℓ.coordPoly_natDegree_le i
  have hcoeff := coeff_prod_sum_eq_prod_coeff (Finset.range k)
    (fun _ => ℓ.coordPoly i) (fun _ => 1) h
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    Finset.prod_const] at hcoeff
  rw [hcoeff]
  -- `coeff 1 (coordPoly i) = dir i`.
  have hone : (ℓ.coordPoly i).coeff 1 = ℓ.dir i := by
    simp only [AffLine.coordPoly, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one]
    simp
  rw [hone]

end Descent

/-! #### The substitution-coefficient identity and the descent lemmas -/

section DescentMain

variable {F : Type*} [CommRing F] {d : ℕ}

open Polynomial (C X)
open scoped BigOperators

/--
**Per-monomial: degree bound under line restriction.**  The image of a single
monomial `monomial m c` under the line substitution has `natDegree ≤
Finsupp.degree m`. -/
lemma aeval_coordPoly_monomial_natDegree_le
    (ℓ : AffLine F d) (m : Fin d →₀ ℕ) (c : F) :
    (MvPolynomial.aeval ℓ.coordPoly (MvPolynomial.monomial m c)).natDegree
      ≤ Finsupp.degree m := by
  rw [MvPolynomial.aeval_monomial]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Finsupp.prod, Finsupp.degree_apply]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  -- `natDegree ((coordPoly i)^(m i)) ≤ m i`
  refine le_trans (Polynomial.natDegree_pow_le) ?_
  calc (m i) * (ℓ.coordPoly i).natDegree ≤ (m i) * 1 :=
          Nat.mul_le_mul_left _ (ℓ.coordPoly_natDegree_le i)
    _ = m i := by rw [mul_one]

/--
**Per-monomial: top coefficient under line restriction.**  The coefficient of the
image of `monomial m c` at degree `Finsupp.degree m` equals
`c · ∏ i ∈ m.support, (ℓ.dir i)^{m i}`. -/
lemma aeval_coordPoly_monomial_coeff_degree
    (ℓ : AffLine F d) (m : Fin d →₀ ℕ) (c : F) :
    (MvPolynomial.aeval ℓ.coordPoly (MvPolynomial.monomial m c)).coeff
        (Finsupp.degree m)
      = c * ∏ i ∈ m.support, (ℓ.dir i) ^ (m i) := by
  rw [MvPolynomial.aeval_monomial]
  -- `algebraMap F F[X] c = C c`.
  have halg : (algebraMap F (Polynomial F)) c = C c := by
    rw [Polynomial.algebraMap_eq]
  rw [halg, Polynomial.coeff_C_mul, Finsupp.prod, Finsupp.degree_apply]
  congr 1
  -- `coeff (∑ i, m i) (∏ i, (coordPoly i)^(m i)) = ∏ i, (dir i)^(m i)`.
  rw [coeff_prod_sum_eq_prod_coeff m.support (fun i => (ℓ.coordPoly i) ^ (m i))
    (fun i => m i) (fun i _ => by
      refine le_trans (Polynomial.natDegree_pow_le) ?_
      calc (m i) * (ℓ.coordPoly i).natDegree ≤ (m i) * 1 :=
              Nat.mul_le_mul_left _ (ℓ.coordPoly_natDegree_le i)
        _ = m i := by rw [mul_one])]
  exact Finset.prod_congr rfl (fun i _ => coordPoly_pow_coeff ℓ i (m i))

end DescentMain

section DescentField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

open Polynomial (C X)
open scoped BigOperators

-- The descent lemmas are purely field-theoretic; the finiteness instances of `F`
-- are part of the ambient namespace context but are not needed here.
omit [Fintype F] [DecidableEq F]

/--
**Substitution-coefficient identity (crux of degree descent).**

The coefficient of `X^(g.totalDegree)` in the line-restriction `restrictToLine g ℓ`
equals the **leading form** of `g` — the homogeneous component of degree
`g.totalDegree` — evaluated at the line direction `ℓ.dir`.

Only the degree-`D` monomials of `g` reach `X^D`, and each such monomial `m` with
coefficient `c` contributes `c · ∏ (ℓ.dir i)^{m i}`, which is exactly
`MvPolynomial.eval ℓ.dir` of `monomial m c`.  Summing over the degree-`D`
monomials reproduces `eval ℓ.dir (homogeneousComponent D g)`.
-/
theorem restrictToLine_coeff_totalDegree
    (g : MvPolynomial (Fin d) F) (ℓ : AffLine F d) :
    (restrictToLine g ℓ).coeff g.totalDegree
      = MvPolynomial.eval ℓ.dir
          (MvPolynomial.homogeneousComponent g.totalDegree g) := by
  classical
  set D := g.totalDegree with hD
  -- Expand `g` as a sum over its support, and push `aeval` + `coeff` through.
  conv_lhs => rw [restrictToLine, g.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  -- RHS: expand the leading form as a sum over degree-`D` monomials and `eval`.
  rw [MvPolynomial.homogeneousComponent_apply, map_sum]
  -- Both sides are sums over `g.support`; compare termwise after killing
  -- low-degree monomials on the left.
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  by_cases hdeg : Finsupp.degree m = D
  · -- A degree-`D` monomial: its top coefficient matches `eval` of the monomial.
    rw [ite_eq_left hdeg]
    rw [← hdeg]
    rw [aeval_coordPoly_monomial_coeff_degree ℓ m ((g).coeff (m))]
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
  · -- A monomial of degree `< D`: it contributes `0` to `coeff D`.
    rw [ite_eq_right hdeg]
    -- `natDegree (aeval … (monomial m c)) ≤ degree m < D`, so `coeff D = 0`.
    have hlt : Finsupp.degree m < D := by
      rcases lt_or_eq_of_le (MvPolynomial.le_totalDegree hm) with h | h
      · exact h
      · exact absurd h hdeg
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    exact lt_of_le_of_lt
      (aeval_coordPoly_monomial_natDegree_le ℓ m ((g).coeff (m))) hlt

/--
**Degree descent — lower bound on the restriction degree.**  If the leading form
of `g` does not vanish at the line direction `ℓ.dir`, then the restriction of `g`
to `ℓ` has degree at least `g.totalDegree` (its `X^(totalDegree)` coefficient is
nonzero). -/
theorem restrictToLine_natDegree_ge
    (g : MvPolynomial (Fin d) F) (ℓ : AffLine F d)
    (hlead : MvPolynomial.eval ℓ.dir
        (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0) :
    g.totalDegree ≤ (restrictToLine g ℓ).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [restrictToLine_coeff_totalDegree]
  exact hlead

/--
**Leading-form degree descent.**

If the leading form of `g` does not vanish at the line direction `ℓ.dir`, and the
restriction of `g` to `ℓ` has degree `≤ r`, then `g` itself has total degree `≤ r`.
The proof combines the lower bound `restrictToLine_natDegree_ge` with the hypothesis. -/
theorem totalDegree_le_of_restrictToLine_natDegree_le
    (g : MvPolynomial (Fin d) F) (ℓ : AffLine F d) (r : ℕ)
    (hlead : MvPolynomial.eval ℓ.dir
        (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0)
    (hdeg : (restrictToLine g ℓ).natDegree ≤ r) :
    g.totalDegree ≤ r :=
  le_trans (restrictToLine_natDegree_ge g ℓ hlead) hdeg

/--
**Leading-form degree descent (nonzero `g`).**

The same statement as `totalDegree_le_of_restrictToLine_natDegree_le`, with the extra
hypothesis `g ≠ 0`: if the leading form `homogeneousComponent g.totalDegree g` does not vanish
at `ℓ.dir` and the restriction of `g` to `ℓ` has degree `≤ r`, then `g.totalDegree ≤ r`. For
nonzero `g` the leading form is nonzero (`homogeneousComponent_totalDegree_ne_zero`), so by
Schwartz–Zippel such a direction exists whenever `g.totalDegree < |F|`. -/
theorem totalDegree_le_of_restrictToLine_natDegree_le_of_ne_zero
    (g : MvPolynomial (Fin d) F) (ℓ : AffLine F d) (r : ℕ)
    (hg : g ≠ 0)
    (hlead : MvPolynomial.eval ℓ.dir
        (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0)
    (hdeg : (restrictToLine g ℓ).natDegree ≤ r) :
    g.totalDegree ≤ r := by
  have _ : MvPolynomial.homogeneousComponent g.totalDegree g ≠ 0 :=
    homogeneousComponent_totalDegree_ne_zero hg
  exact totalDegree_le_of_restrictToLine_natDegree_le g ℓ r hlead hdeg

end DescentField

end
end PCP.RazSafra
