import PCP.GoldreichSudan.Lemma56.SameWitness.Oracles

/-!
# Goldreich–Sudan Lemma 5.6: uniqueness of oracles passing all checks

Part of the proof of Lemma 5.6 of Goldreich–Sudan (*Locally Testable Codes and PCPs of
Almost-Linear Length*). A polynomial of total degree below `dParam h m` whose own oracle tuple
satisfies all checks (1)–(7) of the proof is the honest merged polynomial of a satisfying
width-three assignment. This uniqueness statement is what the paper's modified soundness uses.
The proof combines the recurrence of conditions (3)–(4) with interpolation in the first (level)
coordinate.
-/

universe u

namespace PCP.GoldreichSudan
section

noncomputable section

namespace RuleSequence

/-- Two `RuleSequence`s with the same grid `ζ`, constraint table `Lhat` and initial function `f`
agree at every level `n ≤ mPrime m + 1`. This is conditions (3)–(4) of Lemma 5.6 read as a
recurrence that determines each level from the previous ones. -/
theorem g_eq_of_eq_data
    {K : Type*} [Field K] {h m : ℕ}
    (S T : RuleSequence K h m)
    (hζ : S.ζ = T.ζ) (hLhat : S.Lhat = T.Lhat) (hf : S.f = T.f) :
    ∀ n : ℕ, n ≤ mPrime m + 1 → S.g n = T.g n := by
  have hzero : S.g 0 = T.g 0 := by
    funext v
    rw [S.g_zero, T.g_zero, hf]
  have hone : S.g 1 = T.g 1 := by
    funext v
    rw [S.rule_zero v, T.rule_zero v, hzero, hLhat]
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn0 : n = 0
      · simpa [hn0] using hzero
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hi : n - 2 < mPrime m := by omega
      let i : Fin (mPrime m) := ⟨n - 2, hi⟩
      have hpred : S.g ((i : ℕ) + 1) = T.g ((i : ℕ) + 1) := by
        apply ih ((i : ℕ) + 1)
        · simp only [i]
          omega
        · simp only [i]
          omega
      have htarget : (i : ℕ) + 2 = n := by
        simp only [i]
        omega
      funext v
      rw [← htarget]
      rw [S.rule_step i v, T.rule_step i v, hζ, hpred]

end RuleSequence

/-- Two polynomials of degree at most `d` in the first variable which agree at `d + 1` distinct
values `alpha i` of the first coordinate, for every value of the remaining coordinates, agree as
functions. -/
theorem mvPolynomial_eval_eq_of_firstDegree_le_of_levels_eq
    {K : Type*} [Field K] {tail d : ℕ}
    (P Q : MvPolynomial (Fin (tail + 1)) K)
    (hP : P.degreeOf 0 ≤ d) (hQ : Q.degreeOf 0 ≤ d)
    (alpha : Fin (d + 1) ↪ K)
    (hlevels : ∀ i : Fin (d + 1), ∀ v : Fin tail → K,
      MvPolynomial.eval (Fin.cons (alpha i) v) P =
        MvPolynomial.eval (Fin.cons (alpha i) v) Q) :
    ∀ z : Fin (tail + 1) → K, MvPolynomial.eval z P = MvPolynomial.eval z Q := by
  intro z
  let v : Fin tail → K := fun i => z i.succ
  have hz : Fin.cons (z 0) v = z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  let pP : Polynomial K :=
    Polynomial.map (MvPolynomial.eval v) ((MvPolynomial.finSuccEquiv K tail) P)
  let pQ : Polynomial K :=
    Polynomial.map (MvPolynomial.eval v) ((MvPolynomial.finSuccEquiv K tail) Q)
  have hpNat : pP.natDegree ≤ d := by
    exact Polynomial.natDegree_map_le.trans
      ((MvPolynomial.natDegree_finSuccEquiv P).trans_le hP)
  have hqNat : pQ.natDegree ≤ d := by
    exact Polynomial.natDegree_map_le.trans
      ((MvPolynomial.natDegree_finSuccEquiv Q).trans_le hQ)
  have hpDeg : pP.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
    exact (Polynomial.degree_le_of_natDegree_le hpNat).trans_lt
      (by exact_mod_cast Nat.lt_succ_self d)
  have hqDeg : pQ.degree < ((d + 1 : ℕ) : WithBot ℕ) := by
    exact (Polynomial.degree_le_of_natDegree_le hqNat).trans_lt
      (by exact_mod_cast Nat.lt_succ_self d)
  have hpInterp : pP =
      Lagrange.interpolate (Finset.univ : Finset (Fin (d + 1))) alpha
        (fun i => Polynomial.eval (alpha i) pP) :=
    Lagrange.eq_interpolate alpha.injective.injOn (by simpa using hpDeg)
  have hqInterp : pQ =
      Lagrange.interpolate (Finset.univ : Finset (Fin (d + 1))) alpha
        (fun i => Polynomial.eval (alpha i) pQ) :=
    Lagrange.eq_interpolate alpha.injective.injOn (by simpa using hqDeg)
  have hpq : pP = pQ := by
    have hvalues : (fun i => Polynomial.eval (alpha i) pP) =
        (fun i => Polynomial.eval (alpha i) pQ) := by
      funext i
      simpa [pP, pQ, MvPolynomial.eval_eq_eval_mv_eval'] using hlevels i v
    exact hpInterp.trans ((congrArg (Lagrange.interpolate Finset.univ alpha) hvalues).trans
      hqInterp.symm)
  rw [← hz]
  simpa [pP, pQ, MvPolynomial.eval_eq_eval_mv_eval'] using
    congrArg (Polynomial.eval (z 0)) hpq

/-- Interpolation in the first coordinate for functions given by `IsPolyWithBounds`: two such
functions with first-coordinate degree bounds at most `d` that agree on the `d + 1` hyperplanes
`z 0 = alpha i` are equal. -/
theorem isPolyWithBounds_eq_of_firstCoordinate_nodes
    {K : Type*} [Field K] {tail d dF dG : ℕ}
    {bF bG : Fin (tail + 1) → ℕ}
    (F G : (Fin (tail + 1) → K) → K)
    (hF : IsPolyWithBounds F dF bF)
    (hG : IsPolyWithBounds G dG bG)
    (hFzero : bF 0 ≤ d) (hGzero : bG 0 ≤ d)
    (alpha : Fin (d + 1) ↪ K)
    (hlevels : ∀ i : Fin (d + 1), ∀ v : Fin tail → K,
      F (Fin.cons (alpha i) v) = G (Fin.cons (alpha i) v)) :
    F = G := by
  obtain ⟨P, _hPtot, hPind, hPeval⟩ := hF
  obtain ⟨Q, _hQtot, hQind, hQeval⟩ := hG
  funext z
  rw [← hPeval z, ← hQeval z]
  exact mvPolynomial_eval_eq_of_firstDegree_le_of_levels_eq P Q
    ((hPind 0).trans hFzero) ((hQind 0).trans hGzero) alpha
    (fun i v => by rw [hPeval, hQeval]; exact hlevels i v) z

/-- The honest merged oracle's level-zero restriction is the canonical width-three low-degree
extension `almssWidthThreeLDE`. -/
theorem almssHonestOracles_levelZeroRestrict
    {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {h p ell m : ℕ}
    (H : Finset K) (enum : Fin h ≃ H)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (levelTag : Fin (mPrime m + 2) ↪ K)
    (z : Fin (m + 1) → K) :
    (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).levelZeroRestrict
        levelTag z =
      almssWidthThreeLDE H blockTag Eorig Eaux x y z := by
  rw [show
    (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag).levelZeroRestrict
        levelTag z =
      MvPolynomial.eval
        (Fin.cons (levelTag 0) (padZero m z))
        (almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) by
      rfl]
  rw [almssHonestMergedPolynomial_eval_level]
  simpa using
    almssPolynomialLevel_eval_zero H enum blockTag Eorig Eaux hzero hone hq L x y
      (padZero m z)

set_option maxHeartbeats 3000000 in
/-- **Complete-oracle uniqueness in Lemma 5.6.** Let `P` have total degree below `dParam h m`,
with `dParam h m < |K|`, and suppose the polynomial oracle tuple of `P` satisfies all ALMSS
checks. Then there is a satisfying width-three assignment `(x, y)` such that `P` is the honest
merged polynomial of `(x, y)`. So one polynomial determines every point, line, curve and input
answer. -/
theorem almssPolynomialOracles_eq_honestMergedPolynomial_of_checks
    {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K}
    (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m)
    (hh : 0 < h) (hfield : dParam h m < Fintype.card K)
    (C : AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux
      hzero hone hq L
      (almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P)) :
    ∃ (x : Fin (p * ell) → ZMod 2)
        (y : Fin (p * ell) → Fin (p * ell) → ZMod 2),
      AlmssWidthThreeSat hq L x y ∧
        P = almssHonestMergedPolynomial H enum blockTag Eorig Eaux
          hzero hone hq L x y levelTag := by
  classical
  let O : AlmssOracles K p h m :=
    almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P
  obtain ⟨x, y, hsat, hlevelZero⟩ :=
    almssChecks_levelZero_eq_widthThreeLDE enum levelTag blockTag Eorig Eaux
      hzero hone hq L O (by simpa [O] using C)
  let Q : MvPolynomial (Fin (mPrime m + 1)) K :=
    almssHonestMergedPolynomial H enum blockTag Eorig Eaux
      hzero hone hq L x y levelTag
  let Oh : AlmssOracles K p h m :=
    almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
  obtain ⟨S, hSζ, hSLhat, hSf, hSlevels⟩ := C.rules
  obtain ⟨T, hTζ, hTLhat, hTf, hTlevels⟩ :=
    almssHonestOracles_rules H enum blockTag Eorig Eaux hzero hone hq L x y levelTag
  have hSTζ : S.ζ = T.ζ := hSζ.trans hTζ.symm
  have hSTLhat : S.Lhat = T.Lhat := hSLhat.trans hTLhat.symm
  have hSTf : S.f = T.f := by
    funext z
    rw [hSf, hTf]
    calc
      O.levelZeroRestrict levelTag z =
          almssWidthThreeLDE H blockTag Eorig Eaux x y z := hlevelZero z
      _ = Oh.levelZeroRestrict levelTag z :=
        (almssHonestOracles_levelZeroRestrict H enum blockTag Eorig Eaux
          hzero hone hq L x y levelTag z).symm
  have hSTlevels : ∀ n : ℕ, n ≤ mPrime m + 1 → S.g n = T.g n :=
    RuleSequence.g_eq_of_eq_data S T hSTζ hSTLhat hSTf
  have hlevels : ∀ i : Fin (mPrime m + 2), ∀ v : Fin (mPrime m) → K,
      MvPolynomial.eval (Fin.cons (levelTag i) v) P =
        MvPolynomial.eval (Fin.cons (levelTag i) v) Q := by
    intro i v
    have hi : (i : ℕ) ≤ mPrime m + 1 := by omega
    have hST := congrFun (hSTlevels i hi) v
    rw [hSlevels i hi, hTlevels i hi] at hST
    exact hST
  have hEval :
      (fun z => MvPolynomial.eval z P) = (fun z => MvPolynomial.eval z Q) := by
    apply isPolyWithBounds_eq_of_firstCoordinate_nodes
      (tail := mPrime m) (d := mPrime m + 1)
      (dF := dParam h m) (dG := dParam h m)
      (bF := fun j => if j = 0 then mPrime m + 1 else dParam h m)
      (bG := fun j => if j = 0 then mPrime m + 1 else dParam h m)
      (alpha := levelTag)
    · simpa [O, almssPolynomialOracles] using C.firstVarDegree
    · simpa [Oh, Q, almssHonestOracles] using
        (almssHonestOracles_firstVarDegree H enum blockTag Eorig Eaux
          hzero hone hq L x y levelTag hh)
    · simp
    · simp
    · exact hlevels
  have hQ : Q.totalDegree < dParam h m := by
    exact almssHonestMergedPolynomial_totalDegree_lt_dParam H enum blockTag Eorig Eaux
      hzero hone hq L x y levelTag hh
  let R : MvPolynomial (Fin (mPrime m + 1)) K := P - Q
  have hRdeg : ∀ j : Fin (mPrime m + 1),
      R.degreeOf j < Fintype.card K := by
    intro j
    exact (MvPolynomial.degreeOf_sub_le j P Q).trans_lt
      (max_lt
        ((MvPolynomial.degreeOf_le_totalDegree P j).trans_lt (hP.trans hfield))
        ((MvPolynomial.degreeOf_le_totalDegree Q j).trans_lt (hQ.trans hfield)))
  have hReval : ∀ z : Fin (mPrime m + 1) → K,
      MvPolynomial.eval z R = 0 := by
    intro z
    simpa [R] using sub_eq_zero.mpr (congrFun hEval z)
  have hRzero : R = 0 :=
    MvPolynomial.eq_zero_of_eval_zero_at_prod_finset R
      (fun _ : Fin (mPrime m + 1) => Finset.univ)
      (by simpa using hRdeg)
      (fun z _ => hReval z)
  refine ⟨x, y, hsat, ?_⟩
  have hsub : P - Q = 0 := by simpa [R] using hRzero
  simpa [Q] using sub_eq_zero.mp hsub

end

end
end PCP.GoldreichSudan
