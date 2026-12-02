import PCP.ABSSW.Algorithm10.MultiDivide
import Mathlib.Algebra.Polynomial.CoeffMem
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Appendix E, Algorithm 10: degree invariants of the ordered division

Algorithm 10 in Appendix E of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (*A simple
algebraic proof of the PCP theorem*, ECCC TR26-134) divides a polynomial `P` in `n + 1`
variables successively, coordinate by coordinate, by the vanishing polynomials
`Z_i = ∏_{h ∈ H} (X_i - h)` (`zeroGridVanishingCoordinate`); the loop is
`appendixEAlgorithm10MultiDivide`. This file proves its degree invariants:

* dividing by `Z_i` makes the degree in `X_i` less than `|H|` and does not increase the degree
  in any other variable, nor the total degree;
* after the whole loop every individual degree of the remainder is less than `|H|`
  (`appendixEAlgorithm10MultiDivide_degree_invariant`), and every term `Z_i · Q_i` has total
  degree at most that of `P` (`appendixEAlgorithm10MultiDivide_term_totalDegree_invariant`);
* if `P` vanishes on the grid `H^{n+1}`, the remainder of the loop over the coordinates in
  increasing order is zero, so `P = ∑ᵢ Z_i · Q_i`
  (`appendixEAlgorithm10CanonicalMultiDivide_certificate_identity`).

Individual degree bounds are converted to membership in `MvPolynomial.degreesLE` through the
multiset `appendixEAlgorithm10BoundMultiset`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The multiset containing `b i` copies of every variable `i`. -/
def appendixEAlgorithm10BoundMultiset {σ : Type*} [Fintype σ]
    (b : σ → ℕ) : Multiset σ :=
  ∑ i, b i • ({i} : Multiset σ)

theorem appendixEAlgorithm10BoundMultiset_count
    {σ : Type*} [Fintype σ] [DecidableEq σ] (b : σ → ℕ) (i : σ) :
    (appendixEAlgorithm10BoundMultiset b).count i = b i := by
  classical
  rw [appendixEAlgorithm10BoundMultiset, Multiset.count_sum']
  simp [Multiset.count_nsmul, Multiset.count_singleton]

/-- Membership in the multiset degree bound follows from all individual
degree bounds. -/
theorem appendixEAlgorithm10_mem_degreesLE_bound
    {σ : Type*} [Fintype σ] (p : MvPolynomial σ F) (b : σ → ℕ)
    (hb : ∀ i, p.degreeOf i ≤ b i) :
    p ∈ MvPolynomial.degreesLE F σ
      (appendixEAlgorithm10BoundMultiset b) := by
  classical
  rw [MvPolynomial.mem_degreesLE]
  apply Multiset.le_iff_count.2
  intro i
  rw [appendixEAlgorithm10BoundMultiset_count, ← MvPolynomial.degreeOf_def]
  exact hb i

theorem appendixEAlgorithm10_degreeOf_le_of_mem_degreesLE_bound
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ F) (b : σ → ℕ)
    (hp : p ∈ MvPolynomial.degreesLE F σ
      (appendixEAlgorithm10BoundMultiset b)) :
    ∀ i, p.degreeOf i ≤ b i := by
  intro i
  rw [MvPolynomial.degreeOf_def]
  calc
    p.degrees.count i ≤
        (appendixEAlgorithm10BoundMultiset b).count i :=
      Multiset.count_le_of_le i hp
    _ = b i := appendixEAlgorithm10BoundMultiset_count b i

theorem appendixEAlgorithm10_degreeOf_succ_le_of_finSucc_coeff_mem
    {n : ℕ} (p : MvPolynomial (Fin (n + 1)) F) (b : Fin n → ℕ)
    (hcoeff : ∀ j : ℕ,
      (MvPolynomial.finSuccEquiv F n p).coeff j ∈
        MvPolynomial.degreesLE F (Fin n)
          (appendixEAlgorithm10BoundMultiset b)) :
    ∀ i : Fin n, p.degreeOf i.succ ≤ b i := by
  intro i
  apply MvPolynomial.degreeOf_le_iff.2
  intro m hm
  have hmem : m.tail ∈
      ((MvPolynomial.finSuccEquiv F n p).coeff (m 0)).support := by
    rw [MvPolynomial.mem_support_coeff_finSuccEquiv]
    simpa using hm
  have hbound := appendixEAlgorithm10_degreeOf_le_of_mem_degreesLE_bound
    ((MvPolynomial.finSuccEquiv F n p).coeff (m 0)) b (hcoeff (m 0)) i
  exact (MvPolynomial.degreeOf_le_iff.1 hbound) _ hmem

theorem appendixEAlgorithm10FirstVanishing_eq_map_C
    {n : ℕ} (H : Finset F) :
    appendixEAlgorithm10FirstVanishing (n := n) H =
      Polynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)
        (∏ x ∈ H, (Polynomial.X - Polynomial.C x)) := by
  unfold appendixEAlgorithm10FirstVanishing
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro x hx
  simp

theorem appendixEAlgorithm10FirstVanishing_coeff_mem_degreesLE_zero
    {n : ℕ} (H : Finset F) (j : ℕ) :
    (appendixEAlgorithm10FirstVanishing (n := n) H).coeff j ∈
      MvPolynomial.degreesLE F (Fin n) 0 := by
  rw [appendixEAlgorithm10FirstVanishing_eq_map_C, Polynomial.coeff_map]
  exact (MvPolynomial.degrees_C _).le

theorem appendixEAlgorithm10FirstVanishing_degree_eq_card
    {n : ℕ} (H : Finset F) :
    (appendixEAlgorithm10FirstVanishing (n := n) H).degree = H.card := by
  have hnat :
      (appendixEAlgorithm10FirstVanishing (n := n) H).natDegree = H.card := by
    unfold appendixEAlgorithm10FirstVanishing
    rw [Polynomial.natDegree_prod_of_monic H
      (fun x => Polynomial.X - Polynomial.C (MvPolynomial.C x))
      (fun x hx => Polynomial.monic_X_sub_C _)]
    simp
  rw [Polynomial.degree_eq_natDegree
    (appendixEAlgorithm10_firstVanishing_monic H).ne_zero, hnat]

theorem appendixEAlgorithm10_modByMonic_coeff_mem_degreesLE
    {n : ℕ} (H : Finset F)
    (p : Polynomial (MvPolynomial (Fin n) F))
    (s : Multiset (Fin n))
    (hp : ∀ j, p.coeff j ∈ MvPolynomial.degreesLE F (Fin n) s) :
    ∀ j, (p %ₘ appendixEAlgorithm10FirstVanishing H).coeff j ∈
      MvPolynomial.degreesLE F (Fin n) s := by
  let Mp : Submodule F (MvPolynomial (Fin n) F) :=
    MvPolynomial.degreesLE F (Fin n) s
  let Mq : Submodule F (MvPolynomial (Fin n) F) :=
    MvPolynomial.degreesLE F (Fin n) 0
  have hp' : ∀ j, p.coeff j ∈ Mp := by
    intro j
    exact hp j
  have hpone : (1 : MvPolynomial (Fin n) F) ∈ Mp := by
    simp [Mp]
  have hq' : (1 : MvPolynomial (Fin n) F) ∈ Mq := by
    rw [MvPolynomial.mem_degreesLE]
    simp
  have hq : ∀ j,
      (appendixEAlgorithm10FirstVanishing (n := n) H).coeff j ∈ Mq := by
    intro j
    exact appendixEAlgorithm10FirstVanishing_coeff_mem_degreesLE_zero H j
  have hpow : Mq ^ p.natDegree = Mq := by
    simpa [Mq] using
      (MvPolynomial.degreesLE_nsmul (R := F) (σ := Fin n) (0) p.natDegree).symm
  have hMq : Mq = 1 := by
    dsimp [Mq]
    exact MvPolynomial.degreesLE_zero
  intro j
  have hmem := Polynomial.coeff_modByMonic_mem_pow_natDegree_mul
    p (appendixEAlgorithm10FirstVanishing H) Mp hp' hpone Mq hq hq' j
  rw [hpow, hMq, one_mul] at hmem
  exact hmem

/-- Dividing a univariate polynomial over `MvPolynomial (Fin n) F` by the monic grid polynomial
`∏_{h ∈ H} (X - h)` preserves the weighted bound `totalDegree (coeff k) + k ≤ d` on its
coefficients. The proof uses the linearity of the remainder `%ₘ`. -/
theorem appendixEAlgorithm10_modByMonic_totalDegree_coeff_bound
    {n : ℕ} (H : Finset F)
    (p : Polynomial (MvPolynomial (Fin n) F)) (d : ℕ)
    (hp : ∀ j, j ∈ p.support → p.coeff j ≠ 0 →
      (p.coeff j).totalDegree + j ≤ d) :
    ∀ k, let Z : Polynomial (MvPolynomial (Fin n) F) :=
        appendixEAlgorithm10FirstVanishing H
      let r := p %ₘ Z
      r.coeff k = 0 ∨ (r.coeff k).totalDegree + k ≤ d := by
  let Z : Polynomial (MvPolynomial (Fin n) F) :=
    appendixEAlgorithm10FirstVanishing H
  have hsum : p %ₘ Z =
      ∑ j ∈ p.support, (Polynomial.monomial j (p.coeff j)) %ₘ Z := by
    calc
      p %ₘ Z = (Polynomial.modByMonicHom Z) p := rfl
      _ = (Polynomial.modByMonicHom Z)
          (p.sum (fun j c => Polynomial.monomial j c)) := by
        rw [p.sum_monomial_eq]
      _ = ∑ j ∈ p.support,
          (Polynomial.modByMonicHom Z)
            (Polynomial.monomial j (p.coeff j)) := by
        rw [Polynomial.sum_def, map_sum]
      _ = _ := by rfl
  have hbase_mem : ∀ j k,
      let r := (Polynomial.monomial j (1 : MvPolynomial (Fin n) F)) %ₘ Z
      r.coeff k ∈ MvPolynomial.degreesLE F (Fin n) 0 := by
    intro j k
    dsimp [Z]
    apply appendixEAlgorithm10_modByMonic_coeff_mem_degreesLE H
      (Polynomial.monomial j (1 : MvPolynomial (Fin n) F)) 0
    intro l
    by_cases h : j = l
    · subst l
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, MvPolynomial.mem_degreesLE]
      simp
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne' h]
      exact Submodule.zero_mem _
  have hbase_le : ∀ j k,
      let r := (Polynomial.monomial j (1 : MvPolynomial (Fin n) F)) %ₘ Z
      r.coeff k |>.totalDegree ≤ 0 := by
    intro j k
    have hm := hbase_mem j k
    dsimp at hm ⊢
    rw [MvPolynomial.degreesLE_zero] at hm
    obtain ⟨y, hy⟩ := Submodule.mem_one.mp hm
    rw [← hy]
    simp
  have hbase_index : ∀ j k,
      let r := (Polynomial.monomial j (1 : MvPolynomial (Fin n) F)) %ₘ Z
      r.coeff k ≠ 0 → k ≤ j := by
    intro j k
    dsimp
    intro hk
    have hkdeg := Polynomial.le_degree_of_ne_zero hk
    have hdeg := Polynomial.degree_modByMonic_le_left
      (p := Polynomial.monomial j (1 : MvPolynomial (Fin n) F)) (q := Z)
    rw [Polynomial.degree_monomial j one_ne_zero] at hdeg
    have hkdeg' : (k : WithBot ℕ) ≤ (j : WithBot ℕ) := hkdeg.trans hdeg
    exact WithBot.coe_le_coe.mp hkdeg'
  have hterm : ∀ j k,
      let r := (Polynomial.monomial j (p.coeff j)) %ₘ Z
      r.coeff k = 0 ∨ (r.coeff k).totalDegree + k ≤ d := by
    intro j k
    let r := (Polynomial.monomial j (p.coeff j)) %ₘ Z
    let r0 := (Polynomial.monomial j (1 : MvPolynomial (Fin n) F)) %ₘ Z
    by_cases hpj : p.coeff j = 0
    · left
      change r.coeff k = 0
      simp [r, hpj]
    have hj : j ∈ p.support := Polynomial.mem_support_iff.mpr hpj
    have hterm_eq : r = p.coeff j • r0 := by
      dsimp [r, r0]
      rw [show Polynomial.monomial j (p.coeff j) =
          p.coeff j • Polynomial.monomial j (1 : MvPolynomial (Fin n) F) by
            rw [Polynomial.smul_monomial]
            simp only [smul_eq_mul, mul_one],
        Polynomial.smul_modByMonic]
    by_cases hbase : r0.coeff k = 0
    · left
      change r.coeff k = 0
      rw [hterm_eq, Polynomial.coeff_smul, hbase]
      simp
    · right
      have hindex := hbase_index j k
        (by simpa [r0] using hbase)
      have hdegbase := hbase_le j k
      dsimp [r0] at hdegbase
      have hbasezero : (r0.coeff k).totalDegree = 0 :=
        Nat.eq_zero_of_le_zero hdegbase
      have hpbound := hp j hj hpj
      have hcoeq : r.coeff k = p.coeff j * r0.coeff k := by
        rw [hterm_eq, Polynomial.coeff_smul]
        rfl
      rw [hcoeq]
      have hmul := MvPolynomial.totalDegree_mul (p.coeff j) (r0.coeff k)
      have hproduct :
          (p.coeff j * r0.coeff k).totalDegree ≤ (p.coeff j).totalDegree := by
        calc
          (p.coeff j * r0.coeff k).totalDegree ≤
              (p.coeff j).totalDegree + (r0.coeff k).totalDegree := hmul
          _ = (p.coeff j).totalDegree := by rw [hbasezero, add_zero]
      omega
  have hcoeff : ∀ k,
      (p %ₘ Z).coeff k =
        ∑ j ∈ p.support,
          ((Polynomial.monomial j (p.coeff j)) %ₘ Z).coeff k := by
    intro k
    rw [hsum]
    induction p.support using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        simp only [Polynomial.coeff_add]
        rw [ih]
  intro k
  dsimp
  by_cases hk : k ≤ d
  · right
    have hsumdeg :
        (∑ j ∈ p.support,
          ((Polynomial.monomial j (p.coeff j)) %ₘ Z).coeff k).totalDegree ≤ d - k := by
      apply MvPolynomial.totalDegree_finsetSum_le
      intro j hj
      have ht := hterm j k
      rcases ht with hz | hbound
      · have hz' :
              (((Polynomial.monomial j (p.coeff j)) %ₘ Z).coeff k) = 0 := by
            simpa using hz
        simp [hz']
      · exact Nat.le_sub_of_add_le hbound
    rw [hcoeff k]
    omega
  · left
    have hklarge : d < k := Nat.lt_of_not_ge hk
    rw [hcoeff k]
    induction p.support using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        have hzero := hterm j k
        rcases hzero with hzero | hbound
        · have hzero' :
              ((Polynomial.monomial j (p.coeff j)) %ₘ Z).coeff k = 0 := by
            simpa using hzero
          simp [hzero', ih]
        · omega

/-- If `P = Z_0 · Q + R` with the degree of `R` in `X_0` less than `|H|`, and `P` has degree
at most `b i` in each variable `X_i`, then `R` has degree at most `b i` in each variable other
than `X_0`. -/
theorem appendixEAlgorithm10_firstRemainder_degreeOf_succ_le
    {n : ℕ} (H : Finset F)
    (P Q R : MvPolynomial (Fin (n + 1)) F) (b : Fin (n + 1) → ℕ)
    (hb : ∀ i, P.degreeOf i ≤ b i)
    (hdiv : P = zeroGridVanishingCoordinate H (0 : Fin (n + 1)) * Q + R)
    (hdeg : (MvPolynomial.finSuccEquiv F n R).degree <
      (MvPolynomial.finSuccEquiv F n
        (zeroGridVanishingCoordinate H (0 : Fin (n + 1)))).degree) :
    ∀ i : Fin n, R.degreeOf i.succ ≤ b i.succ := by
  let E := MvPolynomial.finSuccEquiv F n
  have hmonic : (appendixEAlgorithm10FirstVanishing (n := n) H).Monic :=
    appendixEAlgorithm10_firstVanishing_monic H
  have htransport :
      E (zeroGridVanishingCoordinate H (0 : Fin (n + 1))) =
        appendixEAlgorithm10FirstVanishing (n := n) H :=
    appendixEAlgorithm10_firstVanishing_transport H
  have hdiv' : E R +
      appendixEAlgorithm10FirstVanishing (n := n) H * E Q = E P := by
    have h := congrArg E hdiv
    rw [map_add, map_mul, htransport] at h
    simpa [add_comm] using h.symm
  have hdeg' : (E R).degree <
      (appendixEAlgorithm10FirstVanishing (n := n) H).degree := by
    rw [← htransport]
    exact hdeg
  have hrem : E P %ₘ appendixEAlgorithm10FirstVanishing (n := n) H = E R := by
    exact (Polynomial.div_modByMonic_unique (E Q) (E R) hmonic
      ⟨hdiv', hdeg'⟩).2
  let btail : Fin n → ℕ := fun i => b i.succ
  have hcoeffP : ∀ j : ℕ,
      (E P).coeff j ∈ MvPolynomial.degreesLE F (Fin n)
        (appendixEAlgorithm10BoundMultiset btail) := by
    intro j
    apply appendixEAlgorithm10_mem_degreesLE_bound
    intro i
    exact (MvPolynomial.degreeOf_coeff_finSuccEquiv P i j).trans (hb i.succ)
  have hcoeffR : ∀ j : ℕ,
      (E R).coeff j ∈ MvPolynomial.degreesLE F (Fin n)
        (appendixEAlgorithm10BoundMultiset btail) := by
    intro j
    rw [← hrem]
    exact appendixEAlgorithm10_modByMonic_coeff_mem_degreesLE H (E P)
      (appendixEAlgorithm10BoundMultiset btail) hcoeffP j
  intro i
  exact appendixEAlgorithm10_degreeOf_succ_le_of_finSucc_coeff_mem R btail
    hcoeffR i

/-- If `P = Z_0 · Q + R` with the degree of `R` in `X_0` less than `|H|`, then the total degree
of `R` is at most that of `P`. -/
theorem appendixEAlgorithm10_firstRemainder_totalDegree_le
    {n : ℕ} (H : Finset F)
    (P Q R : MvPolynomial (Fin (n + 1)) F)
    (hdiv : P = zeroGridVanishingCoordinate H (0 : Fin (n + 1)) * Q + R)
    (hdeg : (MvPolynomial.finSuccEquiv F n R).degree <
      (MvPolynomial.finSuccEquiv F n
        (zeroGridVanishingCoordinate H (0 : Fin (n + 1)))).degree) :
    R.totalDegree ≤ P.totalDegree := by
  let E := MvPolynomial.finSuccEquiv F n
  have hmonic : (appendixEAlgorithm10FirstVanishing (n := n) H).Monic :=
    appendixEAlgorithm10_firstVanishing_monic H
  have htransport :
      E (zeroGridVanishingCoordinate H (0 : Fin (n + 1))) =
        appendixEAlgorithm10FirstVanishing (n := n) H :=
    appendixEAlgorithm10_firstVanishing_transport H
  have hdiv' : E R +
      appendixEAlgorithm10FirstVanishing (n := n) H * E Q = E P := by
    have h := congrArg E hdiv
    rw [map_add, map_mul, htransport] at h
    simpa [add_comm] using h.symm
  have hdeg' : (E R).degree <
      (appendixEAlgorithm10FirstVanishing (n := n) H).degree := by
    rw [← htransport]
    exact hdeg
  have hrem : E P %ₘ appendixEAlgorithm10FirstVanishing (n := n) H = E R := by
    exact (Polynomial.div_modByMonic_unique (E Q) (E R) hmonic
      ⟨hdiv', hdeg'⟩).2
  have hcoeff : ∀ j : ℕ, (E P).coeff j ≠ 0 →
      ((E P).coeff j).totalDegree + j ≤ P.totalDegree := by
    intro j hj
    exact MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P j hj
  have hremcoeff : ∀ j : ℕ, (E R).coeff j = 0 ∨
      ((E R).coeff j).totalDegree + j ≤ P.totalDegree := by
    intro j
    rw [← hrem]
    exact appendixEAlgorithm10_modByMonic_totalDegree_coeff_bound H
      (E P) P.totalDegree (fun j _ hj => hcoeff j hj) j
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hcoeffmem :
      m.tail ∈ ((E R).coeff (m 0)).support := by
    rw [MvPolynomial.mem_support_coeff_finSuccEquiv]
    simpa using hm
  have hcne : (E R).coeff (m 0) ≠ 0 := by
    intro hz
    rw [hz] at hcoeffmem
    simp at hcoeffmem
  have hb := hremcoeff (m 0)
  rcases hb with hzero | hb
  · exact False.elim (hcne hzero)
  · have htail := MvPolynomial.le_totalDegree hcoeffmem
    have hsum :
        m.sum (fun _ e => e) =
          m 0 + m.tail.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype m, Finsupp.sum_fintype m.tail]
      · simp only [Fin.sum_univ_succ]
        simp_rw [Finsupp.tail_apply]
      · intro i; simp
      · intro i; simp
    rw [hsum]
    omega

theorem appendixEAlgorithm10_coordinateRemainder_totalDegree_le
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P Q R : MvPolynomial (Fin (n + 1)) F)
    (hdiv : P = zeroGridVanishingCoordinate H i * Q + R)
    (hdeg :
      let e := Equiv.swap i 0
      (MvPolynomial.finSuccEquiv F n (MvPolynomial.rename e R)).degree <
        (MvPolynomial.finSuccEquiv F n
          (MvPolynomial.rename e (zeroGridVanishingCoordinate H i))).degree) :
    R.totalDegree ≤ P.totalDegree := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i 0
  have hswap : MvPolynomial.rename e
      (zeroGridVanishingCoordinate H i) =
      zeroGridVanishingCoordinate H 0 :=
    appendixEAlgorithm10_swap_vanishing H i
  have hdiv' :
      MvPolynomial.rename e P =
        zeroGridVanishingCoordinate H 0 * MvPolynomial.rename e Q +
          MvPolynomial.rename e R := by
    have h := congrArg (MvPolynomial.rename e) hdiv
    rw [map_add, map_mul, hswap] at h
    exact h
  have hdeg' :
      (MvPolynomial.finSuccEquiv F n (MvPolynomial.rename e R)).degree <
        (MvPolynomial.finSuccEquiv F n
          (zeroGridVanishingCoordinate H 0)).degree := by
    rw [← hswap]
    exact hdeg
  have hfirst := appendixEAlgorithm10_firstRemainder_totalDegree_le H
    (MvPolynomial.rename e P) (MvPolynomial.rename e Q)
    (MvPolynomial.rename e R) hdiv' hdeg'
  have hfirst' :
      (MvPolynomial.renameEquiv F e R).totalDegree ≤
        (MvPolynomial.renameEquiv F e P).totalDegree := by
    simpa only [MvPolynomial.renameEquiv_apply] using hfirst
  rw [MvPolynomial.totalDegree_renameEquiv,
    MvPolynomial.totalDegree_renameEquiv] at hfirst'
  exact hfirst'

/-- If `P` has total degree at most `d`, then every term `Z_j · Q_j` produced by the division
loop over a duplicate-free coordinate list, and the final remainder, have total degree at
most `d`. -/
theorem appendixEAlgorithm10MultiDivide_term_totalDegree_invariant
    {n : ℕ} (H : Finset F)
    (is : List (Fin (n + 1))) (hnodup : is.Nodup)
    (P : MvPolynomial (Fin (n + 1)) F) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    let out := appendixEAlgorithm10MultiDivide H is P
    (∀ j, j ∈ is →
      (zeroGridVanishingCoordinate H j * out.1 j).totalDegree ≤ d) ∧
      out.2.totalDegree ≤ d := by
  induction is generalizing P with
  | nil =>
      simp only [appendixEAlgorithm10MultiDivide]
      exact ⟨by simp, hP⟩
  | cons i is ih =>
      simp only [List.nodup_cons] at hnodup
      let qr := appendixEAlgorithm10PolyDivideWitness H i P
      let Q := qr.1
      let R := qr.2
      let tail := appendixEAlgorithm10MultiDivide H is R
      have hspec := appendixEAlgorithm10PolyDivideWitness_spec H i P
      have hdiv : P = zeroGridVanishingCoordinate H i * Q + R := by
        exact hspec.1
      have hRdeg : R.totalDegree ≤ P.totalDegree := by
        exact appendixEAlgorithm10_coordinateRemainder_totalDegree_le H i P Q R
          hdiv hspec.2
      have hRbudget : R.totalDegree ≤ d := hRdeg.trans hP
      have hprodEq : zeroGridVanishingCoordinate H i * Q = P - R := by
        rw [hdiv]
        ring
      have hprod :
          (zeroGridVanishingCoordinate H i * Q).totalDegree ≤ d := by
        rw [hprodEq]
        exact (MvPolynomial.totalDegree_sub P R).trans
          (max_le hP hRbudget)
      have htail := ih hnodup.2 R hRbudget
      change
        (∀ j, j ∈ i :: is →
          (zeroGridVanishingCoordinate H j *
            (if j = i then Q else tail.1 j)).totalDegree ≤ d) ∧
          tail.2.totalDegree ≤ d
      constructor
      · intro j hj
        simp only [List.mem_cons] at hj
        by_cases hji : j = i
        · subst j
          simpa using hprod
        · have hjis : j ∈ is := hj.resolve_left hji
          simpa [hji] using htail.1 j hjis
      · exact htail.2

theorem appendixEAlgorithm10CanonicalMultiDivide_term_totalDegree_le
    {n : ℕ} (H : Finset F) (P : MvPolynomial (Fin (n + 1)) F)
    (d : ℕ) (hP : P.totalDegree ≤ d) :
    ∀ i : Fin (n + 1),
      (zeroGridVanishingCoordinate H i *
        (appendixEAlgorithm10MultiDivide H
          (appendixEAlgorithm10CoordinateOrder n) P).1 i).totalDegree ≤ d := by
  have horder := appendixEAlgorithm10MultiDivide_term_totalDegree_invariant H
    (appendixEAlgorithm10CoordinateOrder n)
    (appendixEAlgorithm10CoordinateOrder_nodup n) P d hP
  intro i
  apply horder.1 i
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem appendixEAlgorithm10_coordinateRemainder_degreeOf_le_of_ne
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P Q R : MvPolynomial (Fin (n + 1)) F) (b : Fin (n + 1) → ℕ)
    (hb : ∀ j, P.degreeOf j ≤ b j)
    (hdiv : P = zeroGridVanishingCoordinate H i * Q + R)
    (hdeg :
      let e := Equiv.swap i 0
      (MvPolynomial.finSuccEquiv F n (MvPolynomial.rename e R)).degree <
        (MvPolynomial.finSuccEquiv F n
          (MvPolynomial.rename e (zeroGridVanishingCoordinate H i))).degree) :
    ∀ j, j ≠ i → R.degreeOf j ≤ b j := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i 0
  have hswap : MvPolynomial.rename e
      (zeroGridVanishingCoordinate H i) =
      zeroGridVanishingCoordinate H 0 :=
    appendixEAlgorithm10_swap_vanishing H i
  have hP' :
      ∀ k, (MvPolynomial.rename e P).degreeOf k ≤ b (e.symm k) := by
    intro k
    have hEq :
        (MvPolynomial.rename e P).degreeOf k =
          P.degreeOf (e.symm k) := by
      simpa only [Equiv.apply_symm_apply] using
        (MvPolynomial.degreeOf_rename_of_injective e.injective (e.symm k))
    rw [hEq]
    exact hb (e.symm k)
  have hdiv' :
      MvPolynomial.rename e P =
        zeroGridVanishingCoordinate H 0 * MvPolynomial.rename e Q +
          MvPolynomial.rename e R := by
    have h := congrArg (MvPolynomial.rename e) hdiv
    rw [map_add, map_mul, hswap] at h
    exact h
  have hdeg' :
      (MvPolynomial.finSuccEquiv F n (MvPolynomial.rename e R)).degree <
        (MvPolynomial.finSuccEquiv F n
          (zeroGridVanishingCoordinate H 0)).degree := by
    rw [← hswap]
    exact hdeg
  have hfirst := appendixEAlgorithm10_firstRemainder_degreeOf_succ_le H
      (MvPolynomial.rename e P) (MvPolynomial.rename e Q)
      (MvPolynomial.rename e R) (fun k => b (e.symm k)) hP' hdiv' hdeg'
  intro j hji
  have hej : e j ≠ 0 := by
    intro hj
    apply hji
    have := congrArg e.symm hj
    simpa [e] using this
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hej
  have hkbound := hfirst k
  have hrename :
      (MvPolynomial.rename e R).degreeOf (e j) = R.degreeOf j :=
    MvPolynomial.degreeOf_rename_of_injective e.injective j
  have hkbound' :
      (MvPolynomial.rename e R).degreeOf (e j) ≤ b (e.symm (e j)) := by
    simpa [hk] using hkbound
  rw [← hrename]
  simpa using hkbound'

theorem appendixEAlgorithm10_coordinateRemainder_degree_lt_card
    {n : ℕ} (H : Finset F) (hH : H.Nonempty) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
    (appendixEAlgorithm10PolyDivideRemainder H i P).degreeOf i < H.card := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i 0
  have hspec :=
    appendixEAlgorithm10PolyDivideRemainder_degree_lt H i P
  have hden :
      (MvPolynomial.finSuccEquiv F n
        (MvPolynomial.rename e (zeroGridVanishingCoordinate H i))).degree =
        H.card := by
    rw [appendixEAlgorithm10_swap_vanishing H i,
      appendixEAlgorithm10_firstVanishing_transport]
    exact appendixEAlgorithm10FirstVanishing_degree_eq_card H
  by_cases hzero : appendixEAlgorithm10PolyDivideRemainder H i P = 0
  · rw [hzero, MvPolynomial.degreeOf_zero]
    exact hH.card_pos
  · have hdeg :
      (MvPolynomial.finSuccEquiv F n
        (MvPolynomial.rename e
          (appendixEAlgorithm10PolyDivideRemainder H i P))).degree <
        (H.card : WithBot ℕ) := by
      rw [← hden]
      exact hspec
    have hnat :
      (MvPolynomial.finSuccEquiv F n
          (MvPolynomial.rename e
            (appendixEAlgorithm10PolyDivideRemainder H i P))).natDegree <
          H.card :=
      (Polynomial.natDegree_lt_iff_degree_lt (by
        intro hz
        apply hzero
        have hr' : MvPolynomial.rename e
            (appendixEAlgorithm10PolyDivideRemainder H i P) = 0 := by
          apply (MvPolynomial.finSuccEquiv F n).injective
          simpa using hz
        have hz' := congrArg (MvPolynomial.rename e.symm) hr'
        rw [MvPolynomial.rename_rename] at hz'
        simp [Function.comp_def] at hz'
        have hid :
            MvPolynomial.rename (fun x : Fin (n + 1) => x)
                (appendixEAlgorithm10PolyDivideRemainder H i P) =
              appendixEAlgorithm10PolyDivideRemainder H i P := by
          exact MvPolynomial.rename_id_apply _
        rw [hid] at hz'
        exact hz')).2 hdeg
    have hdegreeOf :
        (MvPolynomial.rename e
          (appendixEAlgorithm10PolyDivideRemainder H i P)).degreeOf 0 <
          H.card := by
      rw [MvPolynomial.natDegree_finSuccEquiv] at hnat
      exact hnat
    have hrename :
        (MvPolynomial.rename e
          (appendixEAlgorithm10PolyDivideRemainder H i P)).degreeOf (e i) =
          (appendixEAlgorithm10PolyDivideRemainder H i P).degreeOf i :=
      MvPolynomial.degreeOf_rename_of_injective e.injective i
    rw [show e i = 0 by simp [e]] at hrename
    rw [← hrename]
    exact hdegreeOf

/-- Degree invariant of the division loop over a duplicate-free coordinate list `is`: if `P` has
degree at most `b j` in each `X_j`, the final remainder has degree less than `|H|` in every
processed coordinate and degree at most `b j` in every coordinate not in `is`. -/
theorem appendixEAlgorithm10MultiDivide_degree_invariant
    {n : ℕ} (H : Finset F) (hH : H.Nonempty)
    (is : List (Fin (n + 1))) (hnodup : is.Nodup)
    (P : MvPolynomial (Fin (n + 1)) F) (b : Fin (n + 1) → ℕ)
    (hb : ∀ j, P.degreeOf j ≤ b j) :
    let out := appendixEAlgorithm10MultiDivide H is P
    (∀ j, j ∈ is → out.2.degreeOf j < H.card) ∧
      (∀ j, j ∉ is → out.2.degreeOf j ≤ b j) := by
  induction is generalizing P b with
  | nil =>
      simp only [appendixEAlgorithm10MultiDivide]
      constructor
      · intro j hj
        simp at hj
      · intro j hj
        exact hb j
  | cons i is ih =>
      simp only [List.nodup_cons] at hnodup
      let qr := appendixEAlgorithm10PolyDivideWitness H i P
      let R := qr.2
      let b' : Fin (n + 1) → ℕ := fun j =>
        if j = i then H.card - 1 else b j
      have hcard : 0 < H.card := hH.card_pos
      have hspec := appendixEAlgorithm10PolyDivideWitness_spec H i P
      have hRstrict : R.degreeOf i < H.card := by
        dsimp [R, qr]
        exact appendixEAlgorithm10_coordinateRemainder_degree_lt_card H hH i P
      have hRbound : ∀ j, R.degreeOf j ≤ b' j := by
        intro j
        by_cases hji : j = i
        · subst j
          simp [b']
          omega
        · dsimp [b']
          simp only [hji, ↓reduceIte]
          dsimp [R, qr]
          exact appendixEAlgorithm10_coordinateRemainder_degreeOf_le_of_ne
            H i P (appendixEAlgorithm10PolyDivideQuotient H i P)
            (appendixEAlgorithm10PolyDivideRemainder H i P) b hb hspec.1 hspec.2 j hji
      have htail := ih hnodup.2 R b' hRbound
      have htailProcessed :
          ∀ j, j ∈ is →
            (appendixEAlgorithm10MultiDivide H is R).2.degreeOf j < H.card :=
        htail.1
      have htailUnprocessed :
          ∀ j, j ∉ is →
            (appendixEAlgorithm10MultiDivide H is R).2.degreeOf j ≤ b' j :=
        htail.2
      change
        (∀ j, j ∈ i :: is →
          (appendixEAlgorithm10MultiDivide H is R).2.degreeOf j < H.card) ∧
          (∀ j, j ∉ i :: is →
            (appendixEAlgorithm10MultiDivide H is R).2.degreeOf j ≤ b j)
      constructor
      · intro j hj
        simp only [List.mem_cons] at hj
        by_cases hji : j = i
        · subst j
          have hbound := htailUnprocessed i (by simpa using hnodup.1)
          simp [b'] at hbound
          omega
        · exact htailProcessed j (hj.resolve_left hji)
      · intro j hj
        have hji : j ≠ i := by
          intro hji
          apply hj
          simp [hji]
        have hjis : j ∉ is := by
          intro hjis
          apply hj
          simp [hji, hjis]
        have hbound := htailUnprocessed j hjis
        simpa [b', hji] using hbound

/-- If `P` vanishes on the grid `H^{n+1}`, so does the remainder of the division loop over all
coordinates in increasing order (it differs from `P` by a combination of the `Z_i`). -/
theorem appendixEAlgorithm10CanonicalMultiDivide_remainder_eval_eq_zero
    {n : ℕ} (H : Finset F) (hH : H.Nonempty)
    (P : MvPolynomial (Fin (n + 1)) F)
    (hP : ∀ a : Fin (n + 1) → F,
      (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0) :
    let out := appendixEAlgorithm10MultiDivide H
      (appendixEAlgorithm10CoordinateOrder n) P
    ∀ a : Fin (n + 1) → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a out.2 = 0 := by
  let out := appendixEAlgorithm10MultiDivide H
    (appendixEAlgorithm10CoordinateOrder n) P
  change ∀ a : Fin (n + 1) → F, (∀ i, a i ∈ H) →
    MvPolynomial.eval a out.2 = 0
  have hinv := appendixEAlgorithm10MultiDivide_degree_invariant H hH
    (appendixEAlgorithm10CoordinateOrder n)
    (appendixEAlgorithm10CoordinateOrder_nodup n) P
    (fun i => P.degreeOf i) (fun i => le_rfl)
  have hdeg : ∀ i, out.2.degreeOf i < H.card := by
    intro i
    have hi : i ∈ appendixEAlgorithm10CoordinateOrder n := by
      by_cases h : i = 0 <;>
        simp [appendixEAlgorithm10CoordinateOrder, h]
    exact hinv.1 i hi
  intro a ha
  have hidentity :
      P = (∑ i ∈ (appendixEAlgorithm10CoordinateOrder n).toFinset,
          zeroGridVanishingCoordinate H i * out.1 i) + out.2 := by
    simpa [out] using appendixEAlgorithm10CanonicalMultiDivide_identity H P
  have heval := congrArg (MvPolynomial.eval a) hidentity
  have hsum :
      MvPolynomial.eval a
          (∑ i ∈ (appendixEAlgorithm10CoordinateOrder n).toFinset,
            zeroGridVanishingCoordinate H i * out.1 i) = 0 := by
    simp only [map_sum, MvPolynomial.eval_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [zeroGridVanishingCoordinate_eval_eq_zero_of_mem H i a (ha i)]
    simp
  rw [map_add] at heval
  rw [hsum, hP a ha, zero_add] at heval
  exact heval.symm

/-- If `P` vanishes on `H^{n+1}`, the remainder of the division loop over all coordinates is
the zero polynomial: it vanishes on the grid and has every individual degree less than `|H|`. -/
theorem appendixEAlgorithm10CanonicalMultiDivide_remainder_eq_zero
    {n : ℕ} (H : Finset F) (hH : H.Nonempty)
    (P : MvPolynomial (Fin (n + 1)) F)
    (hP : ∀ a : Fin (n + 1) → F,
      (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0) :
    (appendixEAlgorithm10MultiDivide H
      (appendixEAlgorithm10CoordinateOrder n) P).2 = 0 := by
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset
    (S := fun _ : Fin (n + 1) => H)
  · intro i
    have hinv := appendixEAlgorithm10MultiDivide_degree_invariant H hH
      (appendixEAlgorithm10CoordinateOrder n)
      (appendixEAlgorithm10CoordinateOrder_nodup n) P
      (fun j => P.degreeOf j) (fun j => le_rfl)
    have hi : i ∈ appendixEAlgorithm10CoordinateOrder n := by
      by_cases h : i = 0 <;>
        simp [appendixEAlgorithm10CoordinateOrder, h]
    exact hinv.1 i hi
  · intro a ha
    exact appendixEAlgorithm10CanonicalMultiDivide_remainder_eval_eq_zero
      H hH P hP a ha

/-- If `P` vanishes on `H^{n+1}`, the quotients `Q_i` returned by the division loop over all
coordinates in increasing order satisfy `P = ∑ᵢ Z_i · Q_i`. -/
theorem appendixEAlgorithm10CanonicalMultiDivide_certificate_identity
    {n : ℕ} (H : Finset F) (hH : H.Nonempty)
    (P : MvPolynomial (Fin (n + 1)) F)
    (hP : ∀ a : Fin (n + 1) → F,
      (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0) :
    P = ∑ i : Fin (n + 1),
      zeroGridVanishingCoordinate H i *
        (appendixEAlgorithm10MultiDivide H
          (appendixEAlgorithm10CoordinateOrder n) P).1 i := by
  let out := appendixEAlgorithm10MultiDivide H
    (appendixEAlgorithm10CoordinateOrder n) P
  have hidentity :
      P = (∑ i ∈ (appendixEAlgorithm10CoordinateOrder n).toFinset,
          zeroGridVanishingCoordinate H i * out.1 i) + out.2 := by
    simpa [out] using appendixEAlgorithm10CanonicalMultiDivide_identity H P
  have hrem : out.2 = 0 := by
    simpa [out] using appendixEAlgorithm10CanonicalMultiDivide_remainder_eq_zero
      H hH P hP
  rw [hrem, add_zero] at hidentity
  have horder :
      (appendixEAlgorithm10CoordinateOrder n).toFinset = Finset.univ := by
    ext i
    by_cases hi : i = 0
    · simp [appendixEAlgorithm10CoordinateOrder, hi]
    · simp [appendixEAlgorithm10CoordinateOrder, hi]
  rw [horder] at hidentity
  simpa [out] using hidentity

end

end
end PCP.ABSSW
