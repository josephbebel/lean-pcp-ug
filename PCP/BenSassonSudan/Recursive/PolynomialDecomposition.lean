import PCP.BenSassonSudan.Basic

/-!
# Polynomial decomposition for recursive Reed–Solomon PCPPs

The algebraic decomposition used in the recursive Reed–Solomon PCPP (PCP of proximity)
construction of Ben-Sasson–Sudan, Section 4. For a monic nonconstant polynomial `q` and any `P`,
there is a unique nested polynomial `Q(X, Y)` with `P(X) = Q(X, q(X))` whose coefficients in the
inner variable `X` all have degree `< deg q`; its outer degree is exactly
`natDegree P / natDegree q` (`existsUnique_nestedPolynomialRepresentation`).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- For monic nonconstant `q`, every `P` can be written as `P = Q(q)`, where `Q` is a polynomial
with coefficients in `F[X]` of degree `< deg q` and `natDegree Q = natDegree P / natDegree q`. -/
theorem exists_nestedPolynomialRepresentation {F : Type*} [Field F]
    (q P : Polynomial F) (hq : q.Monic) (hqdeg : 0 < q.degree) :
    ∃ Q : Polynomial (Polynomial F), Polynomial.eval q Q = P ∧
      (∀ i, (Q.coeff i).degree < q.degree) ∧
      Q.natDegree = P.natDegree / q.natDegree := by
  have aux : ∀ n : ℕ, ∀ P : Polynomial F, P.natDegree ≤ n →
      ∃ Q : Polynomial (Polynomial F), Polynomial.eval q Q = P ∧
        (∀ i, (Q.coeff i).degree < q.degree) ∧
        Q.natDegree = P.natDegree / q.natDegree := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro P hPn
        by_cases hP0 : P = 0
        · subst P
          refine ⟨0, by simp, ?_, ?_⟩
          intro i
          exact (WithBot.bot_lt_coe 0).trans hqdeg
          simp
        · let r : Polynomial F := P %ₘ q
          let t : Polynomial F := P /ₘ q
          by_cases ht0 : t = 0
          · refine ⟨Polynomial.C P, by simp, ?_, ?_⟩
            intro i
            by_cases hi : i = 0
            · subst i
              have hPdeg : P.degree < q.degree :=
                (Polynomial.divByMonic_eq_zero_iff hq).mp ht0
              simpa using hPdeg
            · have hzero : (Polynomial.C P).coeff i = 0 := by
                exact Polynomial.coeff_C_of_ne_zero hi
              rw [hzero, Polynomial.degree_zero]
              exact (WithBot.bot_lt_coe 0).trans hqdeg
            have hq0 : q ≠ 0 := by
              intro hq0
              subst q
              simp at hqdeg
            have hPdeg : P.degree < q.degree :=
              (Polynomial.divByMonic_eq_zero_iff hq).mp ht0
            rw [Polynomial.degree_eq_natDegree hq0] at hPdeg
            have hPnatlt : P.natDegree < q.natDegree :=
              (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hPdeg
            have hdiv : P.natDegree / q.natDegree = 0 :=
              Nat.div_eq_of_lt hPnatlt
            simp [hdiv]
          · have htlt : t.natDegree < n := by
              have htP : t.degree < P.degree :=
                Polynomial.degree_divByMonic_lt P q hP0 hqdeg
              have htPnat : t.natDegree < P.natDegree := by
                apply (Polynomial.natDegree_lt_iff_degree_lt ht0).mpr
                simpa [Polynomial.degree_eq_natDegree hP0,
                  Polynomial.degree_eq_natDegree ht0] using htP
              exact htPnat.trans_le hPn
            obtain ⟨Q', hQ'eval, hQ'coeff, hQ'bound⟩ :=
              ih t.natDegree htlt t le_rfl
            let Q : Polynomial (Polynomial F) := Polynomial.C r + Polynomial.X * Q'
            refine ⟨Q, ?_, ?_, ?_⟩
            · simp only [Q, Polynomial.eval_add, Polynomial.eval_C,
                Polynomial.eval_mul, Polynomial.eval_X, hQ'eval]
              simpa [r, t] using Polynomial.modByMonic_add_div P q
            · intro i
              by_cases hi : i = 0
              · subst i
                have hrem : r.degree < q.degree :=
                  Polynomial.degree_modByMonic_lt P hq
                simpa [Q, r] using hrem
              · have hcoeff : Q.coeff i = Q'.coeff (i - 1) := by
                  rw [show i = (i - 1) + 1 by omega]
                  simp [Q, Polynomial.coeff_X_mul]
                rw [hcoeff]
                exact hQ'coeff (i - 1)
            · have hq0 : q ≠ 0 := by
                intro hq0
                subst q
                simp at hqdeg
              have htdiv0 : P /ₘ q ≠ 0 := by
                simpa [t] using ht0
              have hqleP : q.degree ≤ P.degree := by
                apply le_of_not_gt
                intro hlt
                apply htdiv0
                exact (Polynomial.divByMonic_eq_zero_iff hq).2 hlt
              have hdegree : q.degree + t.degree = P.degree := by
                simpa [t] using
                  (Polynomial.degree_add_divByMonic (p := P) (q := q) hq hqleP)
              have hPnat : P.natDegree = q.natDegree + t.natDegree := by
                rw [Polynomial.degree_eq_natDegree hq0,
                  Polynomial.degree_eq_natDegree ht0,
                  Polynomial.degree_eq_natDegree hP0] at hdegree
                exact_mod_cast hdegree.symm
              have hQ'0 : Q' ≠ 0 := by
                intro hQ'0
                apply ht0
                rw [← hQ'eval, hQ'0]
                simp
              have hQnat : Q.natDegree = Q'.natDegree + 1 := by
                change (Polynomial.C r + Polynomial.X * Q').natDegree = _
                rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
                · simp [hQ'0]
                · simp [hQ'0]
              have hqnatpos : 0 < q.natDegree :=
                (Polynomial.natDegree_pos_iff_degree_pos).mpr hqdeg
              rw [hQnat, hPnat, hQ'bound]
              simpa [Nat.mul_one, Nat.add_comm] using
                (Nat.mul_add_div hqnatpos 1 t.natDegree).symm
  exact aux P.natDegree P le_rfl

/-- If `q` is monic nonconstant, every coefficient of `Q` has degree `< deg q`, and `Q(q) = 0`,
then `Q = 0`. -/
theorem eval_eq_zero_of_innerDegree_lt {F : Type*} [Field F]
    (q : Polynomial F) (Q : Polynomial (Polynomial F))
    (hq : q.Monic) (hqdeg : 0 < q.degree)
    (hQcoeff : ∀ i, (Q.coeff i).degree < q.degree)
    (hQeval : Polynomial.eval q Q = 0) :
    Q = 0 := by
  have hq0 : q ≠ 0 := by
    intro hq0
    subst q
    simp at hqdeg
  have aux : ∀ n : ℕ, ∀ Q : Polynomial (Polynomial F),
      Q.natDegree ≤ n →
      (∀ i, (Q.coeff i).degree < q.degree) →
      Polynomial.eval q Q = 0 → Q = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro Q hQn hQcoeff hQeval
        by_cases hQ0 : Q = 0
        · exact hQ0
        · have hdiv : q ∣ Q.coeff 0 := by
            have hidentity := congrArg (Polynomial.eval q)
              (Polynomial.X_mul_divX_add Q)
            have hrel : q * Polynomial.eval q (Polynomial.divX Q) + Q.coeff 0 = 0 := by
              rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
                Polynomial.eval_C, hQeval] at hidentity
              exact hidentity
            refine ⟨-Polynomial.eval q (Polynomial.divX Q), ?_⟩
            calc
              Q.coeff 0 = -(q * Polynomial.eval q (Polynomial.divX Q)) := by
                apply eq_neg_of_add_eq_zero_left
                simpa [add_comm] using hrel
              _ = q * (-Polynomial.eval q (Polynomial.divX Q)) := by ring
          have hQ0coeff : Q.coeff 0 = 0 :=
            Polynomial.eq_zero_of_dvd_of_degree_lt hdiv (hQcoeff 0)
          have hQdiv : Q = Polynomial.X * Q.divX := by
            calc
              Q = Polynomial.X * Q.divX + Polynomial.C (Q.coeff 0) :=
                (Polynomial.X_mul_divX_add Q).symm
              _ = Polynomial.X * Q.divX := by simp [hQ0coeff]
          have hdiv0 : Polynomial.divX Q ≠ 0 := by
            intro hdiv0
            apply hQ0
            rw [hQdiv, hdiv0, mul_zero]
          have hdivEval : Polynomial.eval q (Polynomial.divX Q) = 0 := by
            have hmul := congrArg (Polynomial.eval q) hQdiv
            have hmul' : q * Polynomial.eval q (Polynomial.divX Q) = 0 := by
              simpa [Polynomial.eval_mul, hQeval] using hmul
            exact (mul_eq_zero.mp hmul').resolve_left hq0
          have hdivlt : (Polynomial.divX Q).natDegree < n := by
            have hdeg : (Polynomial.divX Q).degree < Q.degree :=
              Polynomial.degree_divX_lt hQ0
            have hnat : (Polynomial.divX Q).natDegree < Q.natDegree := by
              apply (Polynomial.natDegree_lt_iff_degree_lt hdiv0).mpr
              simpa [Polynomial.degree_eq_natDegree hQ0,
                Polynomial.degree_eq_natDegree hdiv0] using hdeg
            exact hnat.trans_le hQn
          have hdivCoeff : ∀ i,
              ((Polynomial.divX Q).coeff i).degree < q.degree := by
            intro i
            simpa [Polynomial.coeff_divX] using hQcoeff (i + 1)
          have hdivzero := ih (Polynomial.divX Q).natDegree hdivlt
            (Polynomial.divX Q) le_rfl hdivCoeff hdivEval
          rw [hdivzero] at hQdiv
          simpa using hQdiv
  exact aux Q.natDegree Q le_rfl hQcoeff hQeval

theorem nestedRepresentation_unique {F : Type*} [Field F]
    (q P : Polynomial F) (Q R : Polynomial (Polynomial F))
    (hq : q.Monic) (hqdeg : 0 < q.degree)
    (hQcoeff : ∀ i, (Q.coeff i).degree < q.degree)
    (hRcoeff : ∀ i, (R.coeff i).degree < q.degree)
    (hQeval : Polynomial.eval q Q = P)
    (hReval : Polynomial.eval q R = P) :
    Q = R := by
  apply sub_eq_zero.mp
  apply eval_eq_zero_of_innerDegree_lt (q := q) (Q := Q - R) hq hqdeg
  · intro i
    rw [Polynomial.coeff_sub]
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt (hQcoeff i) (hRcoeff i))
  · rw [Polynomial.eval_sub, hQeval, hReval, sub_self]

/-- For monic nonconstant `q`, there is exactly one `Q` with `P = Q(q)`, every coefficient of
degree `< deg q`, and `natDegree Q = natDegree P / natDegree q`. The uniqueness argument
(`nestedRepresentation_unique`) uses only the coefficient bound. -/
theorem existsUnique_nestedPolynomialRepresentation {F : Type*} [Field F]
    (q P : Polynomial F) (hq : q.Monic) (hqdeg : 0 < q.degree) :
    ∃! Q : Polynomial (Polynomial F),
      Polynomial.eval q Q = P ∧
        (∀ i, (Q.coeff i).degree < q.degree) ∧
        Q.natDegree = P.natDegree / q.natDegree := by
  obtain ⟨Q, hQeval, hQcoeff, hQbound⟩ :=
    exists_nestedPolynomialRepresentation q P hq hqdeg
  refine ⟨Q, ⟨hQeval, hQcoeff, hQbound⟩, ?_⟩
  intro R hR
  exact (nestedRepresentation_unique q P Q R hq hqdeg hQcoeff hR.2.1 hQeval hR.1).symm

end

end
end PCP.BenSassonSudan
