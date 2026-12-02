import UniqueGames.EldanMoshkovitz.ProjectedHermite.CanonicalPolynomial
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Splitting a canonical polynomial into a polynomial part and a square-root part

In the proof of Proposition 6.2.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean
Unique Games* (ECCC TR20-093), two vectors are rotated into a canonical plane, where the three
canonical coordinates take the values `(a, bρ, bδ)` with `δ = √(1 − ρ²)`.  A polynomial `p` in the
three canonical coordinates then becomes `Pe(a, b, ρ) + δ · Po(a, b, ρ)` for polynomials `Pe`, `Po`
(`exists_quadratic_sqrt_decomposition`).  The degrees are controlled by the weight
`quadraticSqrtWeight d = d₀ + 2d₁ + 2d₂` of a monomial
(`exists_quadratic_sqrt_decomposition_of_weight_le`), and for the polynomial of the `h₂` term the
weight is at most `3k`, which gives the paper's degree bound `3k`
(`exists_canonicalH2_quadratic_sqrt_decomposition_degree_le`).  Finally `δ` is replaced by a
one-variable polynomial `q(ρ)` (`quadraticPolynomializedPart`), with total degree bounds
`5k + 6`, and `8k` when `k ≥ 2`.
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

noncomputable section

open MvPolynomial

/-- The weight `d₀ + 2d₁ + 2d₂` of a canonical monomial `X₀^{d₀} X₁^{d₁} X₂^{d₂}`: an upper bound
on its total degree in `(a, b, ρ)` after substituting `(a, bρ, bδ)` and using `δ² = 1 − ρ²`. -/
def quadraticSqrtWeight (d : Fin 3 →₀ ℕ) : ℕ :=
  d 0 + 2 * d 1 + 2 * d 2

lemma quadraticSqrtWeight_add (d e : Fin 3 →₀ ℕ) :
    quadraticSqrtWeight (d + e) = quadraticSqrtWeight d + quadraticSqrtWeight e := by
  simp [quadraticSqrtWeight]
  omega

/-- A monomial in a univariate polynomial embedded at coordinate `i` is a pure power of `X i`. -/
lemma support_polynomial_aeval_X
    {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (p : Polynomial R) (i : Fin 3) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (Polynomial.aeval (X i) p : MvPolynomial (Fin 3) ℝ).support) :
    ∃ n ≤ p.natDegree, d = Finsupp.single i n := by
  classical
  rw [Polynomial.aeval_eq_sum_range] at hd
  have hsum := support_sum hd
  simp only [Finset.mem_biUnion, Finset.mem_range] at hsum
  obtain ⟨n, hn, hterm⟩ := hsum
  have hpow : d ∈ ((X i : MvPolynomial (Fin 3) ℝ) ^ n).support :=
    support_smul hterm
  rw [support_X_pow] at hpow
  simp only [Finset.mem_singleton] at hpow
  exact ⟨n, by omega, hpow⟩

lemma eval_polynomial_aeval_X_real
    (p : Polynomial ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    eval x (Polynomial.aeval (X i) p : MvPolynomial (Fin 3) ℝ) = p.eval (x i) := by
  rw [Polynomial.aeval_eq_sum_range, eval_sum, Polynomial.eval_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Algebra.smul_def, eval_mul, eval_pow, eval_X]
  simp [MvPolynomial.algebraMap_eq]

lemma totalDegree_polynomial_aeval_X_real_le
    (p : Polynomial ℝ) (i : Fin 3) :
    (Polynomial.aeval (X i) p : MvPolynomial (Fin 3) ℝ).totalDegree ≤ p.natDegree := by
  rw [totalDegree, Finset.sup_le_iff]
  intro d hd
  obtain ⟨n, hn, rfl⟩ := support_polynomial_aeval_X p i hd
  simpa using hn

lemma quadraticSqrtWeight_polynomial_aeval_X_zero_le
    {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (p : Polynomial R) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (Polynomial.aeval (X 0) p : MvPolynomial (Fin 3) ℝ).support) :
    quadraticSqrtWeight d ≤ p.natDegree := by
  obtain ⟨n, hn, rfl⟩ := support_polynomial_aeval_X p 0 hd
  simpa [quadraticSqrtWeight] using hn

lemma quadraticSqrtWeight_polynomial_aeval_X_le
    {R : Type*} [CommSemiring R] [Algebra R ℝ]
    (p : Polynomial R) (i : Fin 3) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (Polynomial.aeval (X i) p : MvPolynomial (Fin 3) ℝ).support) :
    quadraticSqrtWeight d ≤ 2 * p.natDegree := by
  obtain ⟨n, hn, rfl⟩ := support_polynomial_aeval_X p i hd
  fin_cases i <;> simp [quadraticSqrtWeight] <;> omega

lemma quadraticSqrtWeight_finsetProd_le_sum
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → MvPolynomial (Fin 3) ℝ) (D : ι → ℕ)
    (hfactor : ∀ i ∈ s, ∀ d ∈ (p i).support, quadraticSqrtWeight d ≤ D i) :
    ∀ d ∈ (∏ i ∈ s, p i).support,
      quadraticSqrtWeight d ≤ ∑ i ∈ s, D i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro d hd
      simp only [Finset.prod_empty, support_one, Finset.mem_singleton] at hd
      subst d
      simp [quadraticSqrtWeight]
  | @insert i s hi ih =>
      intro d hd
      rw [Finset.prod_insert hi] at hd
      have hadd := support_mul (p i) (∏ j ∈ s, p j) hd
      rw [Finset.mem_add] at hadd
      obtain ⟨a, ha, b, hb, hab⟩ := hadd
      subst d
      rw [quadraticSqrtWeight_add, Finset.sum_insert hi]
      exact Nat.add_le_add
        (hfactor i (Finset.mem_insert_self i s) a ha)
        (ih (fun j hj => hfactor j (Finset.mem_insert_of_mem hj)) b hb)

lemma quadraticSqrtWeight_finsetSum_le
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → MvPolynomial (Fin 3) ℝ) (D : ℕ)
    (hsummand : ∀ i ∈ s, ∀ d ∈ (p i).support, quadraticSqrtWeight d ≤ D) :
    ∀ d ∈ (∑ i ∈ s, p i).support, quadraticSqrtWeight d ≤ D := by
  classical
  intro d hd
  have hsum := support_sum hd
  simp only [Finset.mem_biUnion] at hsum
  obtain ⟨i, hi, hid⟩ := hsum
  exact hsummand i hi d hid

/-- The axis Hermite factor costs one degree per source Hermite degree. -/
lemma quadraticSqrtWeight_canonicalAxisHermitePolynomial_le {N : ℕ}
    (l : Fin (N + 1)) (α : Fin (N + 1) → ℕ)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ (canonicalAxisHermitePolynomial l α).support) :
    quadraticSqrtWeight d ≤ ∑ i : Fin (N + 1), α i := by
  apply quadraticSqrtWeight_finsetProd_le_sum
    (Finset.univ : Finset (Fin (N + 1)))
    (fun i =>
      if i = l then
        Polynomial.aeval (X (0 : Fin 3)) (Polynomial.hermite (α i))
      else
        C (Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α i))))
    α
  · intro i hi d hid
    by_cases hil : i = l
    · rw [ite_eq_left hil] at hid
      simpa only [Polynomial.natDegree_hermite] using
        quadraticSqrtWeight_polynomial_aeval_X_zero_le
          (Polynomial.hermite (α i)) hid
    · rw [ite_eq_right hil] at hid
      by_cases hc : Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α i)) = 0
      · rw [support_C, ite_eq_left hc] at hid
        simp at hid
      · rw [support_C, ite_eq_right hc] at hid
        simp only [Finset.mem_singleton] at hid
        subst d
        simp [quadraticSqrtWeight]
  · exact hd

/-- The canonical plane Hermite factor costs two ordinary degrees per source Hermite degree. -/
lemma quadraticSqrtWeight_canonicalPlaneHermitePolynomial_le {N : ℕ}
    (l m : Fin (N + 1)) (α : Fin (N + 1) → ℕ)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ (canonicalPlaneHermitePolynomial l m α).support) :
    quadraticSqrtWeight d ≤ 2 * ∑ i : Fin (N + 1), α i := by
  have hraw := quadraticSqrtWeight_finsetProd_le_sum
    (Finset.univ : Finset (Fin (N + 1)))
    (fun i =>
      if i = l then
        Polynomial.aeval (X (1 : Fin 3)) (Polynomial.hermite (α i))
      else if i = m then
        Polynomial.aeval (X (2 : Fin 3)) (Polynomial.hermite (α i))
      else
        C (Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α i))))
    (fun i => 2 * α i) (by
      intro i hi d hid
      by_cases hil : i = l
      · rw [ite_eq_left hil] at hid
        simpa only [Polynomial.natDegree_hermite] using
          quadraticSqrtWeight_polynomial_aeval_X_le
            (Polynomial.hermite (α i)) 1 hid
      · rw [ite_eq_right hil] at hid
        by_cases him : i = m
        · rw [ite_eq_left him] at hid
          simpa only [Polynomial.natDegree_hermite] using
            quadraticSqrtWeight_polynomial_aeval_X_le
              (Polynomial.hermite (α i)) 2 hid
        · rw [ite_eq_right him] at hid
          by_cases hc : Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α i)) = 0
          · rw [support_C, ite_eq_left hc] at hid
            simp at hid
          · rw [support_C, ite_eq_right hc] at hid
            simp only [Finset.mem_singleton] at hid
            subst d
            simp [quadraticSqrtWeight]) d hd
  simpa [Finset.mul_sum] using hraw

lemma quadraticSqrtWeight_canonicalHermiteProduct_le {N : ℕ}
    (c : ℝ) (l m : Fin (N + 1))
    (α β : Fin (N + 1) → ℕ) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (C c * canonicalAxisHermitePolynomial l α *
      canonicalPlaneHermitePolynomial l m β).support) :
    quadraticSqrtWeight d ≤
      (∑ i : Fin (N + 1), α i) + 2 * ∑ i : Fin (N + 1), β i := by
  have hadd := support_mul
    (C c * canonicalAxisHermitePolynomial l α)
    (canonicalPlaneHermitePolynomial l m β) hd
  rw [Finset.mem_add] at hadd
  obtain ⟨da, hda, db, hdb, hab⟩ := hadd
  subst d
  rw [quadraticSqrtWeight_add]
  apply Nat.add_le_add
  · have hsubset := support_smul
      (a := c) (f := canonicalAxisHermitePolynomial l α)
    rw [smul_eq_C_mul] at hsubset
    exact quadraticSqrtWeight_canonicalAxisHermitePolynomial_le l α (hsubset hda)
  · exact quadraticSqrtWeight_canonicalPlaneHermitePolynomial_le l m β hdb

/-- The polynomial `canonicalH2Polynomial` of the `h₂` term has weighted degree at most `3k`. -/
lemma quadraticSqrtWeight_canonicalH2Polynomial_le {N k : ℕ}
    (l m : Fin (N + 1)) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ (canonicalH2Polynomial (k := k) l m).support) :
    quadraticSqrtWeight d ≤ 3 * k := by
  apply quadraticSqrtWeight_finsetSum_le
    (Finset.univ : Finset (Fin k → Fin (N + 1)))
    (fun I => ∑ J : Fin k → Fin (N + 1), ∑ K : Fin k → Fin (N + 1),
      C (∫ θ : Fin (N + 1) → ℝ,
        (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
          ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
        ∂(equatorialLaw N l)) *
      canonicalAxisHermitePolynomial l (multIdx J) *
      canonicalPlaneHermitePolynomial l m (multIdx K))
    (3 * k)
  · intro I hI dI hdI
    apply quadraticSqrtWeight_finsetSum_le
      (Finset.univ : Finset (Fin k → Fin (N + 1)))
      (fun J => ∑ K : Fin k → Fin (N + 1),
        C (∫ θ : Fin (N + 1) → ℝ,
          (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
            ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
          ∂(equatorialLaw N l)) *
        canonicalAxisHermitePolynomial l (multIdx J) *
        canonicalPlaneHermitePolynomial l m (multIdx K))
      (3 * k)
    · intro J hJ dJ hdJ
      apply quadraticSqrtWeight_finsetSum_le
        (Finset.univ : Finset (Fin k → Fin (N + 1)))
        (fun K =>
          C (∫ θ : Fin (N + 1) → ℝ,
            (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
            ∂(equatorialLaw N l)) *
          canonicalAxisHermitePolynomial l (multIdx J) *
          canonicalPlaneHermitePolynomial l m (multIdx K))
        (3 * k)
      · intro K hK dK hdK
        have hterm := quadraticSqrtWeight_canonicalHermiteProduct_le
          (∫ θ : Fin (N + 1) → ℝ,
            (∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              ∏ j : Fin k, projPerpMatrix θ (K j) (I j)
            ∂(equatorialLaw N l))
          l m (multIdx J) (multIdx K) hdK
        have hJsum : ∑ i : Fin (N + 1), multIdx J i = k := by
          simpa [multiDegree] using multiDegree_multIdx J
        have hKsum : ∑ i : Fin (N + 1), multIdx K i = k := by
          simpa [multiDegree] using multiDegree_multIdx K
        rw [hJsum, hKsum] at hterm
        omega
      · exact hdJ
    · exact hdI
  · exact hd

/-- The polynomial `r · a^{d₀} b^{d₁+s} ρ^{d₁} (1 − ρ²)^t` in the coordinates `(a, b, ρ)`: the
contribution of the monomial `r X^d` after writing `δ^{2t}` as `(1 − ρ²)^t`.  The parameter `s` is
the total power of `b` supplied by the third canonical coordinate. -/
def quadraticMonomialPart (d : Fin 3 →₀ ℕ) (r : ℝ) (s t : ℕ) :
    MvPolynomial (Fin 3) ℝ :=
  C r * X 0 ^ d 0 * X 1 ^ (d 1 + s) * X 2 ^ d 1 *
    (1 - X 2 ^ 2) ^ t

lemma totalDegree_quadraticMonomialPart_le
    (d : Fin 3 →₀ ℕ) (r : ℝ) (s t : ℕ) :
    (quadraticMonomialPart d r s t).totalDegree ≤
      d 0 + 2 * d 1 + s + 2 * t := by
  let P0 : MvPolynomial (Fin 3) ℝ := C r * X 0 ^ d 0
  let P1 : MvPolynomial (Fin 3) ℝ := P0 * X 1 ^ (d 1 + s)
  let P2 : MvPolynomial (Fin 3) ℝ := P1 * X 2 ^ d 1
  let Q : MvPolynomial (Fin 3) ℝ := 1 - X 2 ^ 2
  have hP0 : P0.totalDegree ≤ d 0 := by
    calc
      P0.totalDegree ≤ (C r).totalDegree + (X 0 ^ d 0).totalDegree :=
        totalDegree_mul _ _
      _ = d 0 := by simp
  have hP1 : P1.totalDegree ≤ d 0 + (d 1 + s) := by
    calc
      P1.totalDegree ≤ P0.totalDegree + (X 1 ^ (d 1 + s)).totalDegree :=
        totalDegree_mul _ _
      _ ≤ d 0 + (d 1 + s) := by simpa using hP0
  have hP2 : P2.totalDegree ≤ d 0 + (d 1 + s) + d 1 := by
    calc
      P2.totalDegree ≤ P1.totalDegree + (X 2 ^ d 1).totalDegree :=
        totalDegree_mul _ _
      _ ≤ d 0 + (d 1 + s) + d 1 := by simpa using hP1
  have hQ : Q.totalDegree ≤ 2 := by
    dsimp [Q]
    exact le_trans (totalDegree_sub _ _) (by simp)
  have hQpow : (Q ^ t).totalDegree ≤ t * 2 := by
    exact le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left t hQ)
  change (P2 * Q ^ t).totalDegree ≤ _
  calc
    (P2 * Q ^ t).totalDegree ≤ P2.totalDegree + (Q ^ t).totalDegree :=
      totalDegree_mul _ _
    _ ≤ (d 0 + (d 1 + s) + d 1) + t * 2 := Nat.add_le_add hP2 hQpow
    _ = d 0 + 2 * d 1 + s + 2 * t := by omega

lemma eval_monomial_even_quadraticPart
    (d : Fin 3 →₀ ℕ) (r a b ρ δ : ℝ) (t : ℕ)
    (hw : d 2 = 2 * t) (hδ : δ ^ 2 = 1 - ρ ^ 2) :
    eval (canonicalCoordinates a (b * ρ) (b * δ)) (monomial d r) =
      eval (canonicalCoordinates a b ρ) (quadraticMonomialPart d r (2 * t) t) := by
  rw [eval_monomial, Finsupp.prod_fintype]
  · rw [Fin.prod_univ_three]
    simp only [canonicalCoordinates_zero, canonicalCoordinates_one, canonicalCoordinates_two]
    simp [quadraticMonomialPart, hw, mul_pow, pow_add, pow_mul, hδ]
    ring
  · intro i
    simp

lemma eval_monomial_odd_quadraticPart
    (d : Fin 3 →₀ ℕ) (r a b ρ δ : ℝ) (t : ℕ)
    (hw : d 2 = 2 * t + 1) (hδ : δ ^ 2 = 1 - ρ ^ 2) :
    eval (canonicalCoordinates a (b * ρ) (b * δ)) (monomial d r) =
      δ * eval (canonicalCoordinates a b ρ)
        (quadraticMonomialPart d r (2 * t + 1) t) := by
  rw [eval_monomial, Finsupp.prod_fintype]
  · rw [Fin.prod_univ_three]
    simp only [canonicalCoordinates_zero, canonicalCoordinates_one, canonicalCoordinates_two]
    simp [quadraticMonomialPart, hw, mul_pow, pow_add, pow_mul, hδ]
    ring
  · intro i
    simp

/-- The split of one monomial `r X^d`: there are `pe`, `po` with
`(r X^d)(a, bρ, bδ) = pe(a, b, ρ) + δ po(a, b, ρ)` whenever `δ² = 1 − ρ²`, with
`deg pe ≤ quadraticSqrtWeight d` and either `po = 0` or `deg po + 1 ≤ quadraticSqrtWeight d`. -/
theorem exists_monomial_quadratic_sqrt_decomposition
    (d : Fin 3 →₀ ℕ) (r : ℝ) :
    ∃ pe po : MvPolynomial (Fin 3) ℝ,
      (∀ a b ρ δ : ℝ, δ ^ 2 = 1 - ρ ^ 2 →
        eval (canonicalCoordinates a (b * ρ) (b * δ)) (monomial d r) =
          eval (canonicalCoordinates a b ρ) pe +
            δ * eval (canonicalCoordinates a b ρ) po) ∧
      pe.totalDegree ≤ quadraticSqrtWeight d ∧
      (po = 0 ∨ po.totalDegree + 1 ≤ quadraticSqrtWeight d) := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' (d 2)
  · refine ⟨quadraticMonomialPart d r (2 * t) t, 0, ?_, ?_, Or.inl rfl⟩
    · intro a b ρ δ hδ
      simp [eval_monomial_even_quadraticPart d r a b ρ δ t ht hδ]
    · calc
        _ ≤ d 0 + 2 * d 1 + (2 * t) + 2 * t :=
          totalDegree_quadraticMonomialPart_le d r (2 * t) t
        _ = quadraticSqrtWeight d := by simp [quadraticSqrtWeight, ht]; omega
  · refine ⟨0, quadraticMonomialPart d r (2 * t + 1) t, ?_, by simp, ?_⟩
    · intro a b ρ δ hδ
      simp [eval_monomial_odd_quadraticPart d r a b ρ δ t ht hδ]
    · right
      calc
        _ ≤ (d 0 + 2 * d 1 + (2 * t + 1) + 2 * t) + 1 :=
          Nat.add_le_add_right
            (totalDegree_quadraticMonomialPart_le d r (2 * t + 1) t) 1
        _ = quadraticSqrtWeight d := by simp [quadraticSqrtWeight, ht]; omega

/-- The split of a polynomial whose monomials all have weight `≤ D`: there are `pe`, `po` with
`p(a, bρ, bδ) = pe(a, b, ρ) + δ po(a, b, ρ)` whenever `δ² = 1 − ρ²`, `deg pe ≤ D`, and either
`po = 0` or `deg po ≤ D − 1`. -/
theorem exists_quadratic_sqrt_decomposition_of_weight_le
    (p : MvPolynomial (Fin 3) ℝ) (D : ℕ)
    (hweight : ∀ d ∈ p.support, quadraticSqrtWeight d ≤ D) :
    ∃ pe po : MvPolynomial (Fin 3) ℝ,
      (∀ a b ρ δ : ℝ, δ ^ 2 = 1 - ρ ^ 2 →
        eval (canonicalCoordinates a (b * ρ) (b * δ)) p =
          eval (canonicalCoordinates a b ρ) pe +
            δ * eval (canonicalCoordinates a b ρ) po) ∧
      pe.totalDegree ≤ D ∧
      (po = 0 ∨ po.totalDegree + 1 ≤ D) := by
  classical
  choose pe po heval hpe hpo using
    fun d : Fin 3 →₀ ℕ =>
      exists_monomial_quadratic_sqrt_decomposition d (p.coeff d)
  let evenPart : MvPolynomial (Fin 3) ℝ := ∑ d ∈ p.support, pe d
  let oddPart : MvPolynomial (Fin 3) ℝ := ∑ d ∈ p.support, po d
  refine ⟨evenPart, oddPart, ?_, ?_, ?_⟩
  · intro a b ρ δ hδ
    rw [← support_sum_monomial_coeff p, eval_sum]
    simp_rw [heval _ a b ρ δ hδ]
    simp only [evenPart, oddPart, eval_sum]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  · dsimp [evenPart]
    apply totalDegree_finsetSum_le
    intro d hd
    exact le_trans (hpe d) (hweight d hd)
  · by_cases hD : D = 0
    · left
      dsimp [oddPart]
      apply Finset.sum_eq_zero
      intro d hd
      rcases hpo d with hzero | hdeg
      · exact hzero
      · have := hweight d hd
        omega
    · right
      have hpart : ∀ d ∈ p.support, (po d).totalDegree ≤ D - 1 := by
        intro d hd
        rcases hpo d with hzero | hdeg
        · rw [hzero]
          simp
        · have := hweight d hd
          omega
      have hsum :
          (∑ d ∈ p.support, po d).totalDegree ≤ D - 1 :=
        totalDegree_finsetSum_le hpart
      dsimp [oddPart]
      omega

/-- The split of the `h₂` polynomial `canonicalH2Polynomial` with the degree bound `3k` of
Proposition 6.2.3: `deg pe ≤ 3k`, and either `po = 0` or `deg po + 1 ≤ 3k`. -/
theorem exists_canonicalH2_quadratic_sqrt_decomposition_degree_le
    {N k : ℕ} (l m : Fin (N + 1)) :
    ∃ pe po : MvPolynomial (Fin 3) ℝ,
      (∀ a b ρ δ : ℝ, δ ^ 2 = 1 - ρ ^ 2 →
        eval (canonicalCoordinates a (b * ρ) (b * δ))
            (canonicalH2Polynomial (k := k) l m) =
          eval (canonicalCoordinates a b ρ) pe +
            δ * eval (canonicalCoordinates a b ρ) po) ∧
      pe.totalDegree ≤ 3 * k ∧
      (po = 0 ∨ po.totalDegree + 1 ≤ 3 * k) := by
  exact exists_quadratic_sqrt_decomposition_of_weight_le
    (canonicalH2Polynomial (k := k) l m) (3 * k)
    (fun d hd => quadraticSqrtWeight_canonicalH2Polynomial_le l m hd)

/-- The polynomial `pe + q(ρ) · po` in the coordinates `(a, b, ρ)`: the split `pe + δ po` with the
square-root factor `δ` replaced by a one-variable polynomial `q` in the correlation coordinate. -/
def quadraticPolynomializedPart
    (pe po : MvPolynomial (Fin 3) ℝ) (q : Polynomial ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  pe + Polynomial.aeval (X 2) q * po

lemma eval_quadraticPolynomializedPart
    (pe po : MvPolynomial (Fin 3) ℝ) (q : Polynomial ℝ) (a b ρ : ℝ) :
    eval (canonicalCoordinates a b ρ) (quadraticPolynomializedPart pe po q) =
      eval (canonicalCoordinates a b ρ) pe +
        q.eval ρ * eval (canonicalCoordinates a b ρ) po := by
  rw [quadraticPolynomializedPart, map_add, map_mul,
    eval_polynomial_aeval_X_real, canonicalCoordinates_two]

lemma totalDegree_quadraticPolynomializedPart_le_five_mul_add_six
    {k : ℕ}
    (pe po : MvPolynomial (Fin 3) ℝ) (q : Polynomial ℝ)
    (hpe : pe.totalDegree ≤ 3 * k)
    (hpo : po = 0 ∨ po.totalDegree + 1 ≤ 3 * k)
    (hq : q.natDegree ≤ 2 * (k + 2) + 2) :
    (quadraticPolynomializedPart pe po q).totalDegree ≤ 5 * k + 6 := by
  have hpo' : po.totalDegree ≤ 3 * k := by
    rcases hpo with hzero | hdeg
    · rw [hzero]
      simp
    · omega
  have hq' :
      (Polynomial.aeval (X 2) q : MvPolynomial (Fin 3) ℝ).totalDegree ≤
        2 * (k + 2) + 2 :=
    le_trans (totalDegree_polynomial_aeval_X_real_le q 2) hq
  have hprod :
      (Polynomial.aeval (X 2) q * po : MvPolynomial (Fin 3) ℝ).totalDegree ≤
        5 * k + 6 := by
    calc
      _ ≤ (Polynomial.aeval (X 2) q : MvPolynomial (Fin 3) ℝ).totalDegree +
          po.totalDegree := totalDegree_mul _ _
      _ ≤ (2 * (k + 2) + 2) + 3 * k := Nat.add_le_add hq' hpo'
      _ ≤ 5 * k + 6 := by omega
  have hpe' : pe.totalDegree ≤ 5 * k + 6 := le_trans hpe (by omega)
  exact le_trans (totalDegree_add _ _) (max_le hpe' hprod)

lemma totalDegree_quadraticPolynomializedPart_le_eight_mul
    {k : ℕ} (hk : 2 ≤ k)
    (pe po : MvPolynomial (Fin 3) ℝ) (q : Polynomial ℝ)
    (hpe : pe.totalDegree ≤ 3 * k)
    (hpo : po = 0 ∨ po.totalDegree + 1 ≤ 3 * k)
    (hq : q.natDegree ≤ 2 * (k + 2) + 2) :
    (quadraticPolynomializedPart pe po q).totalDegree ≤ 8 * k := by
  have hpo' : po.totalDegree ≤ 3 * k := by
    rcases hpo with hzero | hdeg
    · rw [hzero]
      simp
    · omega
  have hq' :
      (Polynomial.aeval (X 2) q : MvPolynomial (Fin 3) ℝ).totalDegree ≤
        2 * (k + 2) + 2 :=
    le_trans (totalDegree_polynomial_aeval_X_real_le q 2) hq
  have hprod :
      (Polynomial.aeval (X 2) q * po : MvPolynomial (Fin 3) ℝ).totalDegree ≤
        8 * k := by
    calc
      _ ≤ (Polynomial.aeval (X 2) q : MvPolynomial (Fin 3) ℝ).totalDegree +
          po.totalDegree := totalDegree_mul _ _
      _ ≤ (2 * (k + 2) + 2) + 3 * k := Nat.add_le_add hq' hpo'
      _ ≤ 8 * k := by omega
  have hpe' : pe.totalDegree ≤ 8 * k := le_trans hpe (by omega)
  exact le_trans (totalDegree_add _ _) (max_le hpe' hprod)

/-- Every canonical three-variable polynomial becomes `Pe + δ * Po` after the substitution
`(a, b * ρ, b * δ)`, provided `δ² = 1 - ρ²`.  Both `Pe` and `Po` are polynomials in the
coordinates `(a, b, ρ)`.

The proof evaluates the polynomial in the quadratic algebra generated by
`δ² = 1 - ρ²`.  In the third-variable step, multiplication by `b * δ` sends
`Pe + δ * Po` to `(1 - ρ²) * b * Po + δ * b * Pe`. -/
theorem exists_quadratic_sqrt_decomposition
    (p : MvPolynomial (Fin 3) ℝ) :
    ∃ pe po : MvPolynomial (Fin 3) ℝ,
      ∀ a b ρ δ : ℝ, δ ^ 2 = 1 - ρ ^ 2 →
        MvPolynomial.eval (canonicalCoordinates a (b * ρ) (b * δ)) p =
          MvPolynomial.eval (canonicalCoordinates a b ρ) pe +
            δ * MvPolynomial.eval (canonicalCoordinates a b ρ) po := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      refine ⟨MvPolynomial.C r, 0, ?_⟩
      intro a b ρ δ hδ
      simp
  | add p q hp hq =>
      obtain ⟨pe, po, hpeo⟩ := hp
      obtain ⟨qe, qo, hqeo⟩ := hq
      refine ⟨pe + qe, po + qo, ?_⟩
      intro a b ρ δ hδ
      rw [MvPolynomial.eval_add, hpeo a b ρ δ hδ, hqeo a b ρ δ hδ]
      simp only [MvPolynomial.eval_add]
      ring
  | mul_X p i hp =>
      obtain ⟨pe, po, hpeo⟩ := hp
      fin_cases i
      · refine ⟨pe * MvPolynomial.X 0, po * MvPolynomial.X 0, ?_⟩
        intro a b ρ δ hδ
        rw [MvPolynomial.eval_mul, hpeo a b ρ δ hδ]
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, canonicalCoordinates_zero]
        change
          ((MvPolynomial.eval (canonicalCoordinates a b ρ) pe +
              δ * MvPolynomial.eval (canonicalCoordinates a b ρ) po) * a) =
            MvPolynomial.eval (canonicalCoordinates a b ρ) pe * a +
              δ * (MvPolynomial.eval (canonicalCoordinates a b ρ) po * a)
        ring
      · refine ⟨pe * (MvPolynomial.X 1 * MvPolynomial.X 2),
          po * (MvPolynomial.X 1 * MvPolynomial.X 2), ?_⟩
        intro a b ρ δ hδ
        rw [MvPolynomial.eval_mul, hpeo a b ρ δ hδ]
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, canonicalCoordinates_one,
          canonicalCoordinates_two]
        change
          ((MvPolynomial.eval (canonicalCoordinates a b ρ) pe +
              δ * MvPolynomial.eval (canonicalCoordinates a b ρ) po) * (b * ρ)) =
            MvPolynomial.eval (canonicalCoordinates a b ρ) pe * (b * ρ) +
              δ * (MvPolynomial.eval (canonicalCoordinates a b ρ) po * (b * ρ))
        ring
      · refine
          ⟨po * (MvPolynomial.X 1 * (1 - MvPolynomial.X 2 ^ 2)),
            pe * MvPolynomial.X 1, ?_⟩
        intro a b ρ δ hδ
        rw [MvPolynomial.eval_mul, hpeo a b ρ δ hδ]
        simp only [MvPolynomial.eval_X, MvPolynomial.eval_sub, map_one,
          MvPolynomial.eval_pow, MvPolynomial.eval_mul, canonicalCoordinates_one,
          canonicalCoordinates_two]
        change
          ((MvPolynomial.eval (canonicalCoordinates a b ρ) pe +
              δ * MvPolynomial.eval (canonicalCoordinates a b ρ) po) * (b * δ)) =
            MvPolynomial.eval (canonicalCoordinates a b ρ) po * (b * (1 - ρ ^ 2)) +
              δ * (MvPolynomial.eval (canonicalCoordinates a b ρ) pe * b)
        rw [← hδ]
        ring

end

end UniqueGames.EldanMoshkovitz
