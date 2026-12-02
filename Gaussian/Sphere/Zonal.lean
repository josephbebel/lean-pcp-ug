import Gaussian.Sphere.Transitivity
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# An `O(n)`-invariant polynomial kernel on the sphere is a polynomial in the inner product

`Gaussian.eq_stdPair_of_invariant` (in `Gaussian.Sphere.Transitivity`) shows that an
`O(n)`-invariant kernel `K` on the unit sphere satisfies `K x y = K e_i (stdPair ⟨x,y⟩ i j)`, i.e.
that it is some function of `⟨x,y⟩`. For the Funk–Hecke-style identity behind Lemma 6.2 of
Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), one
needs more: that this function is a polynomial of no larger degree. That is
`Gaussian.exists_zonal_polynomial`:

> if `y ↦ K(e_i, y)` is given by a polynomial `p` of total degree `≤ ℓ`, and `K` is
> `O(n)`-invariant, then there is a one-variable polynomial `q` of degree `≤ ℓ` with
> `K x y = q(⟨x,y⟩)` for all unit vectors `x, y`.

The file also proves `Gaussian.mem_span_of_degree_le`: a family of one-variable polynomials with
one member of each degree `0, …, ℓ` spans the polynomials of degree `≤ ℓ`. Finally,
`Gaussian.exists_zonal_polynomial_dotProduct_pow` applies `exists_zonal_polynomial` to the kernel
`⟨x,y⟩^m`.

## Removing the square root

Restricting `p` to the reference curve `t ↦ t e_i + √(1−t²) e_j` a priori produces a polynomial in
`t` and `√(1−t²)`, which is not a polynomial in `t`. The odd powers of `√(1−t²)` are killed by
the reflection in coordinate `j`: that reflection is orthogonal and fixes `e_i`, so it leaves
`K(e_i, ·)` invariant while sending `√(1−t²) ↦ −√(1−t²)`.

The decomposition is `Gaussian.exists_axisPair_polynomial`: for every `p` there are `q_e, q_o`
with

`p(t e_i + s e_j) = q_e(t) + s · q_o(t)` whenever `s² = 1 − t²`,

`deg q_e ≤ deg p` and `deg q_o < deg p`.

## Implementation notes

The decomposition is proved monomial by monomial, not by `MvPolynomial.induction_on`, which cannot
carry a degree bound: in the case `p₁ + p₂` the hypotheses bound by `deg p₁` and by `deg p₂`, and
`deg (p₁ + p₂)` can be strictly smaller than both (cancellation), so the bound to be proved does
not follow. The proof works with the support sum directly: only the exponent patterns `d`
supported on `{i, j}` survive the restriction, each contributing `c_d t^{d i} s^{d j}`, and
`s^{d j}` is `(1−t²)^{d j / 2}` times `1` or `s` according to the parity of `d j`.

`Polynomial.degree` (valued in `WithBot ℕ`), not `natDegree`, is what makes the strict bound on
`q_o` correct at `deg p = 0`, where `q_o` must be `0` and `degree 0 = ⊥`.
-/

open scoped BigOperators
open Matrix

namespace Gaussian

noncomputable section

variable {n : ℕ}

/-! ## The sign flip in one coordinate -/

/-- The diagonal orthogonal matrix that negates the `j`-th coordinate. -/
def signFlipMatrix (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun l => if l = j then (-1 : ℝ) else 1)

lemma signFlipMatrix_mul_transpose_self (j : Fin n) :
    signFlipMatrix j * (signFlipMatrix j)ᵀ = 1 := by
  classical
  rw [signFlipMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [show (fun l : Fin n => (if l = j then (-1 : ℝ) else 1) * (if l = j then (-1 : ℝ) else 1))
      = fun _ : Fin n => (1 : ℝ) by funext l; split_ifs <;> norm_num]
  exact Matrix.diagonal_one

lemma signFlipMatrix_mulVec (j : Fin n) (x : Fin n → ℝ) (l : Fin n) :
    (signFlipMatrix j *ᵥ x) l = if l = j then -x l else x l := by
  classical
  rw [signFlipMatrix, Matrix.mulVec_diagonal]
  split_ifs <;> ring

/-! ## The reference curve `t e_i + s e_j` -/

/-- The point `t e_i + s e_j`.  With `s = √(1−t²)` this is `stdPair t i j`. -/
def axisPair (t s : ℝ) (i j : Fin n) : Fin n → ℝ :=
  t • Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ)

lemma stdPair_eq_axisPair (t : ℝ) (i j : Fin n) :
    stdPair t i j = axisPair t (Real.sqrt (1 - t ^ 2)) i j := rfl

lemma axisPair_apply_left {i j : Fin n} (hij : i ≠ j) (t s : ℝ) :
    axisPair t s i j i = t := by
  classical
  simp [axisPair, hij.symm]

lemma axisPair_apply_right {i j : Fin n} (hij : i ≠ j) (t s : ℝ) :
    axisPair t s i j j = s := by
  classical
  simp [axisPair, hij]

lemma axisPair_apply_of_ne {i j l : Fin n} (hli : l ≠ i) (hlj : l ≠ j) (t s : ℝ) :
    axisPair t s i j l = 0 := by
  classical
  simp [axisPair, hli, hlj]

/-- The sign flip in coordinate `j` reverses the second parameter of the reference curve. -/
lemma signFlipMatrix_mulVec_axisPair {i j : Fin n} (hij : i ≠ j) (t s : ℝ) :
    signFlipMatrix j *ᵥ axisPair t s i j = axisPair t (-s) i j := by
  classical
  funext l
  rw [signFlipMatrix_mulVec]
  by_cases hlj : l = j
  · subst hlj
    rw [ite_eq_left rfl, axisPair_apply_right hij, axisPair_apply_right hij]
  · rw [ite_eq_right hlj]
    by_cases hli : l = i
    · subst hli
      rw [axisPair_apply_left hij, axisPair_apply_left hij]
    · rw [axisPair_apply_of_ne hli hlj, axisPair_apply_of_ne hli hlj]

/-! ## Restricting a polynomial to the reference curve -/

/-- Only the exponent patterns supported on `{i, j}` survive the restriction; the others meet a
zero coordinate. -/
lemma prod_axisPair_pow {i j : Fin n} (hij : i ≠ j) (d : Fin n →₀ ℕ) (t s : ℝ) :
    (∏ l, (axisPair t s i j l) ^ (d l))
      = if (∀ l, l ≠ i → l ≠ j → d l = 0) then t ^ d i * s ^ d j else 0 := by
  classical
  by_cases h : ∀ l, l ≠ i → l ≠ j → d l = 0
  · rw [ite_eq_left h]
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hrest : ∀ l ∈ Finset.univ, l ∉ ({i, j} : Finset (Fin n)) →
        (axisPair t s i j l) ^ (d l) = 1 := by
      intro l _ hl
      have hli : l ≠ i := fun hc => hl (by simp [hc])
      have hlj : l ≠ j := fun hc => hl (by simp [hc])
      rw [h l hli hlj, pow_zero]
    rw [← Finset.prod_subset hsub hrest, Finset.prod_pair hij,
      axisPair_apply_left hij, axisPair_apply_right hij]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨l, hli, hlj, hdl⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    rw [axisPair_apply_of_ne hli hlj, zero_pow hdl]

/-- The restriction of `p` to the reference curve, as a sum over the surviving exponents. -/
lemma eval_axisPair_eq_sum {i j : Fin n} (hij : i ≠ j) (p : MvPolynomial (Fin n) ℝ) (t s : ℝ) :
    MvPolynomial.eval (axisPair t s i j) p
      = ∑ d ∈ p.support.filter (fun d => ∀ l, l ≠ i → l ≠ j → d l = 0),
          p.coeff d * (t ^ d i * s ^ d j) := by
  classical
  rw [MvPolynomial.eval_eq']
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [prod_axisPair_pow hij]
  split_ifs <;> simp

/-! ## The even/odd decomposition -/

/-- The even/odd decomposition.  Restricted to the curve `t e_i + s e_j` with `s² = 1 − t²`, a
polynomial `p` splits as `q_e(t) + s q_o(t)`, with `deg q_e ≤ deg p` and `deg q_o < deg p`. -/
theorem exists_axisPair_polynomial {i j : Fin n} (hij : i ≠ j) (p : MvPolynomial (Fin n) ℝ) :
    ∃ qe qo : Polynomial ℝ,
      qe.degree ≤ (p.totalDegree : WithBot ℕ) ∧
      qo.degree < (p.totalDegree : WithBot ℕ) ∧
      ∀ t s : ℝ, s ^ 2 = 1 - t ^ 2 →
        MvPolynomial.eval (axisPair t s i j) p = qe.eval t + s * qo.eval t := by
  classical
  set S : Finset (Fin n →₀ ℕ) :=
    p.support.filter (fun d => ∀ l, l ≠ i → l ≠ j → d l = 0) with hS
  set F : (Fin n →₀ ℕ) → Polynomial ℝ := fun d =>
    Polynomial.C (p.coeff d) * Polynomial.X ^ (d i) * (1 - Polynomial.X ^ 2) ^ (d j / 2) with hF
  -- the exponent sum of a surviving pattern is bounded by the total degree
  have hdeg : ∀ d ∈ S, d i + d j ≤ p.totalDegree := by
    intro d hd
    have hdmem : d ∈ p.support := (Finset.mem_filter.1 hd).1
    have hle : (d.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hdmem
    have hsum : (d.sum fun _ e => e) = ∑ l, d l := by
      simpa using Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
    have hpair : d i + d j = ∑ l ∈ ({i, j} : Finset (Fin n)), d l :=
      (Finset.sum_pair hij).symm
    have hmono : ∑ l ∈ ({i, j} : Finset (Fin n)), d l ≤ ∑ l, d l :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  -- each term has degree at most `d i + d j`
  have hFdeg : ∀ d, (F d).degree ≤ ((d i + 2 * (d j / 2) : ℕ) : WithBot ℕ) := by
    intro d
    have h1 : (Polynomial.C (p.coeff d) * Polynomial.X ^ (d i)).degree ≤ ((d i : ℕ) : WithBot ℕ) := by
      refine le_trans (Polynomial.degree_mul_le _ _) ?_
      have hC : (Polynomial.C (p.coeff d)).degree ≤ 0 := Polynomial.degree_C_le
      have hX : ((Polynomial.X : Polynomial ℝ) ^ (d i)).degree ≤ ((d i : ℕ) : WithBot ℕ) :=
        le_of_eq (Polynomial.degree_X_pow _)
      simpa using add_le_add hC hX
    have h2 : (((1 : Polynomial ℝ) - Polynomial.X ^ 2) ^ (d j / 2)).degree
        ≤ ((2 * (d j / 2) : ℕ) : WithBot ℕ) := by
      have hbase : ((1 : Polynomial ℝ) - Polynomial.X ^ 2).degree ≤ ((2 : ℕ) : WithBot ℕ) := by
        refine le_trans (Polynomial.degree_sub_le _ _) ?_
        refine max_le ?_ (le_of_eq (Polynomial.degree_X_pow _))
        exact le_trans Polynomial.degree_one_le (by exact_mod_cast Nat.zero_le 2)
      refine le_trans (Polynomial.degree_pow_le_of_le _ hbase) ?_
      push_cast
      rw [mul_comm]
    refine le_trans (Polynomial.degree_mul_le _ _) ?_
    calc (Polynomial.C (p.coeff d) * Polynomial.X ^ (d i)).degree
          + (((1 : Polynomial ℝ) - Polynomial.X ^ 2) ^ (d j / 2)).degree
        ≤ ((d i : ℕ) : WithBot ℕ) + ((2 * (d j / 2) : ℕ) : WithBot ℕ) := add_le_add h1 h2
      _ = ((d i + 2 * (d j / 2) : ℕ) : WithBot ℕ) := by push_cast; ring
  refine ⟨∑ d ∈ S.filter (fun d => Even (d j)), F d,
          ∑ d ∈ S.filter (fun d => ¬ Even (d j)), F d, ?_, ?_, ?_⟩
  · -- degree of the even part
    refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le ?_)
    intro d hd
    have hdS : d ∈ S := (Finset.mem_filter.1 hd).1
    refine le_trans (hFdeg d) ?_
    have := hdeg d hdS
    have h2 : d i + 2 * (d j / 2) ≤ p.totalDegree := by omega
    exact_mod_cast h2
  · -- degree of the odd part: strictly smaller
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe _)).2 ?_
    intro d hd
    have hdS : d ∈ S := (Finset.mem_filter.1 hd).1
    have hodd : ¬ Even (d j) := (Finset.mem_filter.1 hd).2
    obtain ⟨c, hc⟩ : Odd (d j) := Nat.not_even_iff_odd.1 hodd
    have := hdeg d hdS
    refine lt_of_le_of_lt (hFdeg d) ?_
    have h2 : d i + 2 * (d j / 2) < p.totalDegree := by omega
    exact_mod_cast h2
  · -- the evaluation identity
    intro t s hs
    have hpow : ∀ d : Fin n →₀ ℕ, (F d).eval t
        = p.coeff d * (t ^ d i * (1 - t ^ 2) ^ (d j / 2)) := by
      intro d
      simp [hF, mul_assoc]
    rw [eval_axisPair_eq_sum hij, ← Finset.sum_filter_add_sum_filter_not S (fun d => Even (d j))]
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      have hev : Even (d j) := (Finset.mem_filter.1 hd).2
      obtain ⟨c, hc⟩ := hev
      have hdiv : d j / 2 = c := by omega
      have : s ^ d j = (1 - t ^ 2) ^ (d j / 2) := by
        rw [hdiv, hc, ← hs, ← pow_mul]
        ring_nf
      rw [hpow d, this]
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      have hodd : ¬ Even (d j) := (Finset.mem_filter.1 hd).2
      obtain ⟨c, hc⟩ := Nat.odd_iff.2 (Nat.not_even_iff.1 hodd)
      have hdiv : d j / 2 = c := by omega
      have : s ^ d j = s * (1 - t ^ 2) ^ (d j / 2) := by
        rw [hdiv, hc, ← hs, ← pow_mul, pow_succ]
        ring
      rw [hpow d, this]
      ring

/-! ## The zonal polynomial of an invariant kernel -/

/-- The point `t e_i + s e_j` (`i ≠ j`) is a unit vector when `s² = 1 − t²`. -/
lemma dotProduct_self_axisPair_of_sq {i j : Fin n} (hij : i ≠ j) {t s : ℝ}
    (hs : s ^ 2 = 1 - t ^ 2) :
    axisPair t s i j ⬝ᵥ axisPair t s i j = 1 := by
  classical
  have hij' : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single j (1 : ℝ)) = 0 := by
    rw [single_dotProduct_one]
    simp [hij]
  have hji' : (Pi.single j (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 0 := by
    rw [single_dotProduct_one]
    simp [hij.symm]
  simp only [axisPair, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_self_single_one, hij', hji']
  nlinarith

/-- **Funk–Hecke for polynomial kernels, without representation theory.** If `K` is
`O(n)`-invariant on pairs of unit vectors, `i ≠ j`, and `K(e_i, ·)` is the polynomial `p`, then
there is a one-variable polynomial `q` with `deg q ≤ totalDegree p` and `K x y = q(⟨x,y⟩)` for all
unit vectors `x, y`. This is the form used in the proof of Eldan–Moshkovitz Lemma 6.2. -/
theorem exists_zonal_polynomial {K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hK : ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q * Qᵀ = 1 → ∀ a b,
      a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → K (Q *ᵥ a) (Q *ᵥ b) = K a b)
    {i j : Fin n} (hij : i ≠ j) (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ y, K (Pi.single i (1 : ℝ)) y = MvPolynomial.eval y p) :
    ∃ q : Polynomial ℝ, q.degree ≤ (p.totalDegree : WithBot ℕ) ∧
      ∀ x y : Fin n → ℝ, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → K x y = q.eval (x ⬝ᵥ y) := by
  classical
  obtain ⟨qe, qo, hqe, hqo, hsplit⟩ := exists_axisPair_polynomial (n := n) hij p
  -- the sign flip in coordinate `j` fixes `e_i`, hence fixes `K (e_i, ·)`
  have hfix : signFlipMatrix j *ᵥ (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
    funext l
    rw [signFlipMatrix_mulVec]
    by_cases hlj : l = j
    · have h0 : (Pi.single i (1 : ℝ) : Fin n → ℝ) l = 0 := by
        rw [hlj]; exact Pi.single_eq_of_ne (Ne.symm hij) 1
      rw [ite_eq_left hlj, h0, neg_zero]
    · rw [ite_eq_right hlj]
  have hflip : ∀ y, y ⬝ᵥ y = 1 →
      MvPolynomial.eval (signFlipMatrix j *ᵥ y) p = MvPolynomial.eval y p := by
    intro y hy
    have h := hK (signFlipMatrix j) (signFlipMatrix_mul_transpose_self j)
      (Pi.single i (1 : ℝ)) y (dotProduct_self_single_one i) hy
    rw [hfix] at h
    rw [← hp, ← hp]
    exact h
  -- so the odd part vanishes along the reference curve
  have hzero : ∀ t : ℝ, t ^ 2 ≤ 1 →
      MvPolynomial.eval (stdPair t i j) p = qe.eval t := by
    intro t ht
    set s : ℝ := Real.sqrt (1 - t ^ 2) with hsdef
    have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    have h1 : MvPolynomial.eval (axisPair t s i j) p = qe.eval t + s * qo.eval t :=
      hsplit t s hs
    have hs' : (-s) ^ 2 = 1 - t ^ 2 := by rw [neg_pow]; simpa using hs
    have h2 : MvPolynomial.eval (axisPair t (-s) i j) p = qe.eval t + (-s) * qo.eval t :=
      hsplit t (-s) hs'
    have h3 : MvPolynomial.eval (axisPair t (-s) i j) p
        = MvPolynomial.eval (axisPair t s i j) p := by
      have haxis : axisPair t s i j ⬝ᵥ axisPair t s i j = 1 :=
        dotProduct_self_axisPair_of_sq hij hs
      rw [← signFlipMatrix_mulVec_axisPair hij]
      exact hflip _ haxis
    rw [stdPair_eq_axisPair, ← hsdef, h1]
    have : s * qo.eval t = 0 := by
      rw [h1, h2] at h3
      linarith
    rw [this, add_zero]
  refine ⟨qe, hqe, ?_⟩
  intro x y hx hy
  have ht : (x ⬝ᵥ y) ^ 2 ≤ 1 := sq_dotProduct_le_one_of_unit hx hy
  rw [eq_stdPair_of_invariant hK hx hy hij, hp, hzero _ ht]

/-! ## A degree-graded family spans

In the proof of Lemma 6.2, once the zonal polynomials `Q_0,…,Q_ℓ` are known to satisfy
`deg Q_m = m` exactly, every polynomial of degree `≤ ℓ` (in particular the `g` of Lemma 6.2) is a
linear combination of them, so the kernel `g(⟨x,y⟩)` is a combination of the corresponding
reproducing kernels. Mathlib has `Polynomial.degreeLE_eq_span_X_pow` for the monomial family
only. -/

/-- **A family with one polynomial of each degree `0,…,ℓ` spans the polynomials of degree `≤ ℓ`.**
Standard triangular elimination: subtract the right multiple of the top member and induct. -/
theorem mem_span_of_degree_le {K : Type*} [Field K] {ℓ : ℕ} (q : ℕ → Polynomial K)
    (hq : ∀ m, m ≤ ℓ → (q m).degree = (m : WithBot ℕ)) (p : Polynomial K)
    (hp : p.degree ≤ (ℓ : WithBot ℕ)) :
    p ∈ Submodule.span K (Set.range (fun m : Fin (ℓ + 1) => q (m : ℕ))) := by
  classical
  set W := Submodule.span K (Set.range (fun m : Fin (ℓ + 1) => q (m : ℕ))) with hW
  have hmemq : ∀ m : ℕ, m ≤ ℓ → q m ∈ W :=
    fun m hm => Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩
  have key : ∀ N : ℕ, N ≤ ℓ → ∀ r : Polynomial K, r.degree ≤ (N : WithBot ℕ) → r ∈ W := by
    intro N
    induction N with
    | zero =>
        intro _ r hr
        have hr0 : r = Polynomial.C (r.coeff 0) :=
          Polynomial.eq_C_of_degree_le_zero (by simpa using hr)
        have h0 : (q 0).degree = (0 : WithBot ℕ) := by simpa using hq 0 (Nat.zero_le _)
        set c0 : K := (q 0).coeff 0 with hc0
        have hq0 : q 0 = Polynomial.C c0 := Polynomial.eq_C_of_degree_le_zero (le_of_eq h0)
        have hc : c0 ≠ 0 := by
          intro hz
          rw [hz, map_zero] at hq0
          rw [hq0] at h0
          simp at h0
        have hsm : r = (r.coeff 0 / c0) • q 0 := by
          rw [hq0, Polynomial.smul_C, smul_eq_mul, div_mul_cancel₀ _ hc]
          exact hr0
        rw [hsm]
        exact Submodule.smul_mem _ _ (hmemq 0 (Nat.zero_le _))
    | succ N ih =>
        intro hN r hr
        have hNle : N ≤ ℓ := by omega
        have hdq : (q (N + 1)).degree = ((N + 1 : ℕ) : WithBot ℕ) := hq (N + 1) hN
        have hqne : q (N + 1) ≠ 0 := by
          intro h
          rw [h, Polynomial.degree_zero] at hdq
          exact WithBot.bot_ne_coe hdq
        have hnd : (q (N + 1)).natDegree = N + 1 :=
          Polynomial.natDegree_eq_of_degree_eq_some hdq
        set b : K := (q (N + 1)).leadingCoeff with hb
        have hbne : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hqne
        have hlead : (q (N + 1)).coeff (N + 1) = b := by
          rw [hb, ← Polynomial.coeff_natDegree, hnd]
        set c : K := r.coeff (N + 1) with hc
        set r' : Polynomial K := r - (c / b) • q (N + 1) with hr'
        have hdeg : r'.degree ≤ (N : WithBot ℕ) := by
          rw [Polynomial.degree_le_iff_coeff_zero]
          intro m hm
          have hmN : N < m := by exact_mod_cast hm
          have hcoeff : r'.coeff m = r.coeff m - (c / b) * (q (N + 1)).coeff m := by
            simp [hr', Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
          rcases Nat.lt_or_ge (N + 1) m with hLt | hLe
          · have h1 : r.coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hr (by exact_mod_cast hLt))
            have h2 : (q (N + 1)).coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_degree_lt (by rw [hdq]; exact_mod_cast hLt)
            rw [hcoeff, h1, h2]
            ring
          · have hEq : m = N + 1 := by omega
            subst hEq
            rw [hcoeff, hlead, div_mul_cancel₀ _ hbne, sub_self]
        have hr'mem : r' ∈ W := ih hNle r' hdeg
        have hsplit : r = r' + (c / b) • q (N + 1) := by rw [hr']; abel
        rw [hsplit]
        exact Submodule.add_mem _ hr'mem (Submodule.smul_mem _ _ (hmemq (N + 1) hN))
  exact key ℓ le_rfl p hp

/-! ## Example: the kernel `⟨x,y⟩^m` -/

/-- The kernel `K x y = ⟨x,y⟩^m` satisfies the hypotheses of `exists_zonal_polynomial` (it is
`O(n)`-invariant and its `e_i`-section is `X_i^m`, of total degree `m`), so for `i ≠ j` there is a
one-variable polynomial `q` of degree `≤ m` with `⟨x,y⟩^m = q(⟨x,y⟩)` on unit vectors. -/
theorem exists_zonal_polynomial_dotProduct_pow (m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    ∃ q : Polynomial ℝ, q.degree ≤ (m : WithBot ℕ) ∧
      ∀ x y : Fin n → ℝ, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → (x ⬝ᵥ y) ^ m = q.eval (x ⬝ᵥ y) := by
  classical
  have hK : ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q * Qᵀ = 1 →
      ∀ a b : Fin n → ℝ, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 →
        ((Q *ᵥ a) ⬝ᵥ (Q *ᵥ b)) ^ m = (a ⬝ᵥ b) ^ m := by
    intro Q hQ a b ha hb
    rw [dotProduct_mulVec_mulVec hQ]
  have hp : ∀ y : Fin n → ℝ, ((Pi.single i (1 : ℝ)) ⬝ᵥ y) ^ m
      = MvPolynomial.eval y ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ m) := by
    intro y
    rw [single_dotProduct_one]
    simp
  obtain ⟨q, hq, hval⟩ :=
    exists_zonal_polynomial (K := fun a b => (a ⬝ᵥ b) ^ m) hK hij
      ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ m) hp
  refine ⟨q, ?_, hval⟩
  rwa [MvPolynomial.totalDegree_X_pow] at hq

end

end Gaussian
