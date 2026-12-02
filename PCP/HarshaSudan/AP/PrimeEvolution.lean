import PCP.HarshaSudan.GapPCS.PolynomialEvolution

/-!
# Polynomial evolution for `AP'` (Lemma 26 and Proposition 27)

Harsha and Sudan, *Small PCPs with low query complexity*, reduce `AP` to polynomial evolution
(Lemma 26) and analyse the resulting rules (Proposition 27). Since the paper's passage from `AP'`
to `AP` does not hold (see the module docstring of `PCP.HarshaSudan.AP.Basic`), this file carries
out both steps for `APPrimeInstance` itself. With assignment dimension `m`, the constraint
dimension is `m + 1`. The candidate assignment polynomial `p₀` lives on `F^{m+1}` and is read at
`(y, 0)`; the first construction rule `ruleOnePrime` substitutes into `ψ` the interpolation of
`T ∘ ρ_1`, the five assignment queries, and the linear form `ρ` as its seventh input.

## Main results

* `apPrimeRuleOne_vanishesOn_grid_iff`: the first rule vanishes on the embedded grid `ι(H)^{m+1}`
  exactly when the assignment read off `p₀` satisfies the instance over `F`.
* `apPrimeInstance_reduces_to_pe`: the `AP'` form of Lemma 26; the polynomial-evolution
  instance with rules `apPrimeRules` (the first rule followed by one zero-amplification per
  coordinate) accepts exactly when `I.AcceptsOver ι`.
* `apPrimeProp27_soundness_uniform`, `apPrimeProp27_completeness`: the `AP'` form of
  Proposition 27.

These results are used in the reduction from `AP'` to the gap problem `GapPCS` (Lemma 10).
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

noncomputable section

/-! ## The first construction rule -/

section RuleOnePrime

variable {F : Type*} [CommRing F] {n : ℕ}

/-- The seven polynomial inputs to `ruleOnePrime`: `That` (the interpolation of `T ∘ ρ_1`), the
five compositions `p₀ ∘ rhoHat i`, and the linear polynomial `rhoLastHat`. -/
def ruleOnePrimeSubst (That : MvPolynomial (Fin n) F)
    (rhoHat : Fin 5 → Matrix (Fin n) (Fin n) F)
    (rhoLastHat : MvPolynomial (Fin n) F) (p₀ : MvPolynomial (Fin n) F) :
    Fin 7 → MvPolynomial (Fin n) F :=
  Fin.cons That
    (Fin.snoc (fun i : Fin 5 => MvPolynomial.bind₁ (matrixSubst (rhoHat i)) p₀) rhoLastHat)

/-- The first construction rule for `AP'`: `p₀ ↦ ψ̂(That, p₀ ∘ ρ̂_1, …, p₀ ∘ ρ̂_5, ρ̂)`, the
substitution of `ruleOnePrimeSubst` into `psiHat`. -/
def ruleOnePrime (That : MvPolynomial (Fin n) F) (psiHat : MvPolynomial (Fin 7) F)
    (rhoHat : Fin 5 → Matrix (Fin n) (Fin n) F)
    (rhoLastHat : MvPolynomial (Fin n) F) : PolyRule F n := fun p₀ =>
  MvPolynomial.bind₁ (ruleOnePrimeSubst That rhoHat rhoLastHat p₀) psiHat

theorem eval_ruleOnePrime (That : MvPolynomial (Fin n) F) (psiHat : MvPolynomial (Fin 7) F)
    (rhoHat : Fin 5 → Matrix (Fin n) (Fin n) F)
    (rhoLastHat : MvPolynomial (Fin n) F) (p₀ : MvPolynomial (Fin n) F) (x : Fin n → F) :
    MvPolynomial.eval x (ruleOnePrime That psiHat rhoHat rhoLastHat p₀) =
      MvPolynomial.eval
        (Fin.cons (MvPolynomial.eval x That)
          (Fin.snoc (fun i : Fin 5 => MvPolynomial.eval ((rhoHat i).mulVec x) p₀)
            (MvPolynomial.eval x rhoLastHat)) : Fin 7 → F)
        psiHat := by
  rw [ruleOnePrime, eval_bind₁']
  have hfun :
      (fun k : Fin 7 => MvPolynomial.eval x (ruleOnePrimeSubst That rhoHat rhoLastHat p₀ k))
        = (Fin.cons (MvPolynomial.eval x That)
          (Fin.snoc (fun i : Fin 5 => MvPolynomial.eval ((rhoHat i).mulVec x) p₀)
            (MvPolynomial.eval x rhoLastHat)) : Fin 7 → F) := by
    funext k
    refine Fin.cases ?_ ?_ k
    · simp [ruleOnePrimeSubst]
    · intro i
      induction i using Fin.lastCases with
      | last => simp only [ruleOnePrimeSubst, Fin.cons_succ, Fin.snoc_last]
      | cast j => simp [ruleOnePrimeSubst, eval_bind₁']
  rw [hfun]

/-- If `ψ̂` has total degree at most `c` and `That`, `rhoLastHat` and `p₀` have total degree at
most `e`, the first rule's output has total degree at most `c * e`. -/
theorem totalDegree_ruleOnePrime_le {c e : ℕ} (That : MvPolynomial (Fin n) F)
    (psiHat : MvPolynomial (Fin 7) F) (rhoHat : Fin 5 → Matrix (Fin n) (Fin n) F)
    (rhoLastHat : MvPolynomial (Fin n) F) (p₀ : MvPolynomial (Fin n) F)
    (hpsi : psiHat.totalDegree ≤ c) (hT : That.totalDegree ≤ e)
    (hrhoLast : rhoLastHat.totalDegree ≤ e) (hp : p₀.totalDegree ≤ e) :
    (ruleOnePrime That psiHat rhoHat rhoLastHat p₀).totalDegree ≤ c * e := by
  classical
  have hcoord : ∀ k : Fin 7,
      (ruleOnePrimeSubst That rhoHat rhoLastHat p₀ k).totalDegree ≤ e := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa [ruleOnePrimeSubst] using hT
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [ruleOnePrimeSubst, Fin.cons_succ, Fin.snoc_last] using hrhoLast
      | cast j =>
          have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
            (R := F) (σ := Fin n) (τ := Fin n) (matrixSubst (rhoHat j)) (D := 1)
            (totalDegree_matrixSubst_le (rhoHat j)) p₀
          rw [MvPolynomial.aeval_eq_bind₁] at h
          have hp' : p₀.totalDegree * 1 ≤ e := by simpa using hp
          simpa only [ruleOnePrimeSubst, Fin.cons_succ, Fin.snoc_castSucc] using h.trans hp'
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := Fin 7) (τ := Fin n) (ruleOnePrimeSubst That rhoHat rhoLastHat p₀)
    (D := e) hcoord psiHat
  rw [MvPolynomial.aeval_eq_bind₁] at h
  exact h.trans (Nat.mul_le_mul_right e hpsi)

end RuleOnePrime

/-! ## The substitutions for an `AP'` instance -/

section APPrimeRule

variable {H : Type*} [Field H] [Fintype H]
  {F : Type*} [Field F] [DecidableEq F] {m : ℕ}

/-- Pad `rho_i : H^(m+1) → H^m` by a final zero coordinate, then transport it to `F`. -/
def apPrimePaddedRhoHat (ι : H →+* F) (I : APPrimeInstance H m) (i : Fin 5) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  fun r c => Fin.lastCases 0 (fun j => ι (I.rho i j c)) r

/-- The linear form `ρ(x) = ∑_j rhoLast_j x_j`, as a polynomial over `F`. -/
def apPrimeRhoLastHat (ι : H →+* F) (I : APPrimeInstance H m) :
    MvPolynomial (Fin (m + 1)) F :=
  ∑ j, MvPolynomial.C (ι (I.rhoLast j)) * MvPolynomial.X j

/-- The interpolation of `x ↦ T(rho_1 x)` on the complete constraint grid. -/
def apPrimeThat (ι : H →+* F) (I : APPrimeInstance H m) :
    MvPolynomial (Fin (m + 1)) F :=
  gridExtend ι (fun x => ι (I.T ((I.rho 0).mulVec x)))

/-- The `APPrime` constraint polynomial transported to `F`. -/
def apPrimePsiHat (ι : H →+* F) (I : APPrimeInstance H m) : MvPolynomial (Fin 7) F :=
  I.psi.map ι

/-- The assignment `H^m → F` read off a polynomial `p₀` on `F^{m+1}`: `y ↦ p₀(ι y, 0)`. -/
def apPrimeAssignmentOf (ι : H →+* F) (p₀ : MvPolynomial (Fin (m + 1)) F)
    (y : Fin m → H) : F :=
  MvPolynomial.eval (Fin.snoc (fun i => ι (y i)) 0) p₀

omit [DecidableEq F] in
theorem apPrimePaddedRhoHat_mulVec (ι : H →+* F) (I : APPrimeInstance H m) (i : Fin 5)
    (x : Fin (m + 1) → H) :
    (apPrimePaddedRhoHat ι I i).mulVec (fun j => ι (x j))
      = Fin.snoc (fun j : Fin m => ι ((I.rho i).mulVec x j)) 0 := by
  funext r
  induction r using Fin.lastCases with
  | last => simp [apPrimePaddedRhoHat, Matrix.mulVec, dotProduct]
  | cast r =>
      simp only [Matrix.mulVec, dotProduct, Fin.snoc_castSucc, map_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp [apPrimePaddedRhoHat]

omit [DecidableEq F] in
theorem eval_apPrimeRhoLastHat (ι : H →+* F) (I : APPrimeInstance H m)
    (x : Fin (m + 1) → H) :
    MvPolynomial.eval (fun j => ι (x j)) (apPrimeRhoLastHat ι I) = ι (I.rhoEval x) := by
  simp [apPrimeRhoLastHat, APPrimeInstance.rhoEval, map_sum]

omit [DecidableEq F] in
theorem totalDegree_apPrimeRhoLastHat_le (ι : H →+* F) (I : APPrimeInstance H m) :
    (apPrimeRhoLastHat ι I).totalDegree ≤ 1 := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro j _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  simp [MvPolynomial.totalDegree_X]

theorem totalDegree_apPrimeThat_le (ι : H →+* F) (I : APPrimeInstance H m) :
    (apPrimeThat ι I).totalDegree ≤ (m + 1) * Fintype.card H := by
  refine (totalDegree_gridExtend_le ι _).trans ?_
  exact Nat.mul_le_mul_left (m + 1) (Nat.sub_le _ _)

omit [DecidableEq F] in
theorem totalDegree_apPrimePsiHat_le (ι : H →+* F) (I : APPrimeInstance H m) :
    (apPrimePsiHat ι I).totalDegree ≤ I.psiDeg :=
  le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) I.psi_totalDegree_le

/-- At an embedded point `ι x` of `H^{m+1}`, the first rule evaluates to `ψ` applied to
`argsOver` of the assignment read off `p₀`. -/
theorem eval_apPrimeRuleOne_grid (ι : H →+* F) (I : APPrimeInstance H m)
    (p₀ : MvPolynomial (Fin (m + 1)) F) (x : Fin (m + 1) → H) :
    MvPolynomial.eval (fun j => ι (x j))
        (ruleOnePrime (apPrimeThat ι I) (apPrimePsiHat ι I)
          (apPrimePaddedRhoHat ι I) (apPrimeRhoLastHat ι I) p₀)
      = MvPolynomial.eval (I.argsOver ι (apPrimeAssignmentOf ι p₀) x) (I.psi.map ι) := by
  rw [eval_ruleOnePrime]
  have hT : MvPolynomial.eval (fun j => ι (x j)) (apPrimeThat ι I)
      = ι (I.T ((I.rho 0).mulVec x)) := by
    simp [apPrimeThat]
  rw [hT, eval_apPrimeRhoLastHat, apPrimePsiHat]
  have hqueries :
      (fun i : Fin 5 => MvPolynomial.eval
        ((apPrimePaddedRhoHat ι I i).mulVec (fun j => ι (x j))) p₀)
        = fun i : Fin 5 => apPrimeAssignmentOf ι p₀ ((I.rho i).mulVec x) := by
    funext i
    rw [apPrimePaddedRhoHat_mulVec]
    rfl
  rw [hqueries]
  rfl

/-- The first rule vanishes on the embedded constraint grid `ι(H)^{m+1}` exactly when the
assignment read off `p₀` satisfies the `AP'` instance over `F`. -/
theorem apPrimeRuleOne_vanishesOn_grid_iff (ι : H →+* F) (I : APPrimeInstance H m)
    (p₀ : MvPolynomial (Fin (m + 1)) F) :
    (∀ z ∈ Fintype.piFinset (fun _ : Fin (m + 1) => gridOf ι),
        MvPolynomial.eval z
          (ruleOnePrime (apPrimeThat ι I) (apPrimePsiHat ι I)
            (apPrimePaddedRhoHat ι I) (apPrimeRhoLastHat ι I) p₀) = 0)
      ↔ I.SatisfiesOver ι (apPrimeAssignmentOf ι p₀) := by
  constructor
  · intro h x
    have hx : (fun j => ι (x j)) ∈
        Fintype.piFinset (fun _ : Fin (m + 1) => gridOf ι) := by
      rw [Fintype.mem_piFinset]
      exact fun j => mem_gridOf ι (x j)
    have := h _ hx
    rwa [eval_apPrimeRuleOne_grid] at this
  · intro h z hz
    rw [Fintype.mem_piFinset] at hz
    let x : Fin (m + 1) → H := fun j => (gridEquiv ι).symm ⟨z j, hz j⟩
    have hz' : z = fun j => ι (x j) := by
      funext j
      exact congrArg Subtype.val ((gridEquiv ι).apply_symm_apply ⟨z j, hz j⟩) |>.symm
    rw [hz', eval_apPrimeRuleOne_grid]
    exact h x

end APPrimeRule

/-! ## Polynomial evolution for `AP'` -/

section APPrimeEvolution

variable {H : Type*} [Field H] [Fintype H]
  {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The `m + 2` construction rules for an `AP'` instance with assignment dimension `m`: the first
rule `ruleOnePrime` on the `m + 1` constraint variables, followed by one zero-amplification
(`zeroAmplifyRule`) per constraint coordinate. -/
def apPrimeRules (ι : H →+* F) (I : APPrimeInstance H m)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    Fin (m + 2) → PolyRule F (m + 1) :=
  Fin.cases
    (ruleOnePrime (apPrimeThat ι I) (apPrimePsiHat ι I)
      (apPrimePaddedRhoHat ι I) (apPrimeRhoLastHat ι I))
    (fun i : Fin (m + 1) => zeroAmplifyRule (gridOf ι) enum i)

omit [Fintype F] in
@[simp] theorem apPrimeRules_zero (ι : H →+* F) (I : APPrimeInstance H m)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    apPrimeRules ι I enum 0 =
      ruleOnePrime (apPrimeThat ι I) (apPrimePsiHat ι I)
        (apPrimePaddedRhoHat ι I) (apPrimeRhoLastHat ι I) := rfl

omit [Fintype F] in
@[simp] theorem apPrimeRules_succ (ι : H →+* F) (I : APPrimeInstance H m)
    (i : Fin (m + 1))
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    apPrimeRules ι I enum i.succ = zeroAmplifyRule (gridOf ι) enum i := rfl

omit [Fintype F] in
theorem peIterate_apPrimeRules_one (ι : H →+* F) (I : APPrimeInstance H m)
    (p₀ : MvPolynomial (Fin (m + 1)) F)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    peIterate (apPrimeRules ι I enum) p₀ 1 = apPrimeRules ι I enum 0 p₀ := by
  rw [peIterate_succ _ _ (show 0 < m + 2 by omega)]
  rfl

omit [Fintype F] in
theorem peIterate_apPrimeRules_succ (ι : H →+* F) (I : APPrimeInstance H m)
    (p₀ : MvPolynomial (Fin (m + 1)) F) {k : ℕ} (hk : k < m + 1)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    peIterate (apPrimeRules ι I enum) p₀ (k + 2) =
      zeroAmplifyRule (gridOf ι) enum ⟨k, hk⟩
        (peIterate (apPrimeRules ι I enum) p₀ (k + 1)) := by
  rw [peIterate_succ _ _ (show k + 1 < m + 2 by omega)]
  rfl

/-- For `k ≤ m + 1`, the `(k+1)`-st iterate vanishes on `F^k × ι(H)^{m+1-k}` (`apGrid`) exactly
when the first iterate vanishes on the embedded grid `ι(H)^{m+1}`. Requires `|H| < |F|`. -/
theorem peIterate_apPrimeRules_vanishesOn_iff (ι : H →+* F) (I : APPrimeInstance H m)
    (hHF : Fintype.card H < Fintype.card F) (p₀ : MvPolynomial (Fin (m + 1)) F)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    ∀ k, k ≤ m + 1 →
      ((∀ x ∈ Fintype.piFinset (apGrid ι (m + 1) k),
          MvPolynomial.eval x (peIterate (apPrimeRules ι I enum) p₀ (k + 1)) = 0)
        ↔ (∀ x ∈ Fintype.piFinset (apGrid ι (m + 1) 0),
          MvPolynomial.eval x (peIterate (apPrimeRules ι I enum) p₀ 1) = 0)) := by
  intro k
  induction k with
  | zero => intro _; exact Iff.rfl
  | succ k ih =>
      intro hk
      have hk' : k < m + 1 := by omega
      rw [peIterate_apPrimeRules_succ (enum := enum) ι I p₀ hk']
      have hcard : (gridOf ι).card < Fintype.card F := by simpa using hHF
      have hamp := zeroAmplifyRule_vanishesOn_iff (gridOf ι) enum ⟨k, hk'⟩ hcard
        (apGrid ι (m + 1) k) (apGrid_apply_self ι k hk')
        (peIterate (apPrimeRules ι I enum) p₀ (k + 1))
      rw [apGrid_update ι k hk'] at hamp
      exact hamp.trans (ih (by omega))

omit [Fintype F] in
/-- If `deg p₀ ≤ (m+1)|H|`, the `(k+1)`-st iterate has total degree at most
`psiDeg · (m+1)|H| + k|H|`. -/
theorem totalDegree_peIterate_apPrimeRules_le (ι : H →+* F) (I : APPrimeInstance H m)
    (p₀ : MvPolynomial (Fin (m + 1)) F)
    (hp : p₀.totalDegree ≤ (m + 1) * Fintype.card H)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    ∀ k, (peIterate (apPrimeRules ι I enum) p₀ (k + 1)).totalDegree
      ≤ I.psiDeg * ((m + 1) * Fintype.card H) + k * Fintype.card H := by
  intro k
  induction k with
  | zero =>
      rw [peIterate_apPrimeRules_one (enum := enum), apPrimeRules_zero (enum := enum)]
      have hfirst := totalDegree_ruleOnePrime_le (c := I.psiDeg)
        (e := (m + 1) * Fintype.card H) (apPrimeThat ι I) (apPrimePsiHat ι I)
        (apPrimePaddedRhoHat ι I) (apPrimeRhoLastHat ι I) p₀
        (totalDegree_apPrimePsiHat_le ι I) (totalDegree_apPrimeThat_le ι I)
        ((totalDegree_apPrimeRhoLastHat_le ι I).trans
          (by
            have hpos : 0 < (m + 1) * Fintype.card H :=
              Nat.mul_pos (by omega) Fintype.card_pos
            omega)) hp
      simpa using hfirst
  | succ k ih =>
      by_cases hk : k < m + 1
      · rw [peIterate_apPrimeRules_succ (enum := enum) ι I p₀ hk]
        refine (totalDegree_zeroAmplifyRule_le _ _ _ _).trans ?_
        rw [card_gridOf]
        have hsucc : (k + 1) * Fintype.card H = k * Fintype.card H + Fintype.card H := by
          ring
        rw [hsucc, ← Nat.add_assoc]
        exact Nat.add_le_add_right ih _
      · have hsame : peIterate (apPrimeRules ι I enum) p₀ (k + 2)
            = peIterate (apPrimeRules ι I enum) p₀ (k + 1) := by
          simp [peIterate, show ¬ (k + 1 < m + 2) by omega]
        rw [hsame]
        refine ih.trans ?_
        have : k * Fintype.card H ≤ (k + 1) * Fintype.card H :=
          Nat.mul_le_mul_right _ (by omega)
        omega

/-- **Lemma 26 for `AP'`.** If `(psiDeg + 1)(m+1)|H| < |F|`, the polynomial-evolution instance
with rules `apPrimeRules` accepts with initial degree bound `(m+1)|H|` exactly when the `AP'`
instance has an `F`-valued satisfying assignment. -/
theorem apPrimeInstance_reduces_to_pe (ι : H →+* F) (I : APPrimeInstance H m)
    (hq : (I.psiDeg + 1) * (m + 1) * Fintype.card H < Fintype.card F)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    (PEInstance.mk (apPrimeRules ι I enum)).Accepts ((m + 1) * Fintype.card H)
      ↔ I.AcceptsOver ι := by
  classical
  have hHle : Fintype.card H ≤ (I.psiDeg + 1) * (m + 1) * Fintype.card H :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hHF : Fintype.card H < Fintype.card F := lt_of_le_of_lt hHle hq
  constructor
  · rintro ⟨p₀, _, hzero⟩
    have hall : ∀ x ∈ Fintype.piFinset (apGrid ι (m + 1) (m + 1)),
        MvPolynomial.eval x (peIterate (apPrimeRules ι I enum) p₀ (m + 2)) = 0 := by
      intro x _
      rw [hzero]
      simp
    have h0 := (peIterate_apPrimeRules_vanishesOn_iff (enum := enum) ι I hHF p₀ (m + 1) le_rfl).1 hall
    rw [apGrid_zero, peIterate_apPrimeRules_one (enum := enum), apPrimeRules_zero (enum := enum)] at h0
    exact ⟨_, (apPrimeRuleOne_vanishesOn_grid_iff ι I p₀).1 h0⟩
  · rintro ⟨A, hA⟩
    let liftA : (Fin (m + 1) → H) → F := fun x => A (fun i => x i.castSucc)
    let p₀ : MvPolynomial (Fin (m + 1)) F := gridExtend ι liftA
    refine ⟨p₀, (totalDegree_gridExtend_le ι liftA).trans
      (Nat.mul_le_mul_left (m + 1) (Nat.sub_le _ _)), ?_⟩
    have hread : apPrimeAssignmentOf ι p₀ = A := by
      funext y
      let y0 : Fin (m + 1) → H := Fin.snoc y 0
      have hpoint : Fin.snoc (fun i => ι (y i)) (0 : F) =
          fun i => ι (y0 i) := by
        funext i
        induction i using Fin.lastCases with
        | last => simp [y0]
        | cast j => simp [y0]
      simp only [apPrimeAssignmentOf]
      change MvPolynomial.eval (Fin.snoc (fun i => ι (y i)) 0) (gridExtend ι liftA) = A y
      rw [hpoint, eval_gridExtend]
      simp [liftA, y0]
    have h0 : ∀ x ∈ Fintype.piFinset (apGrid ι (m + 1) 0),
        MvPolynomial.eval x (peIterate (apPrimeRules ι I enum) p₀ 1) = 0 := by
      rw [apGrid_zero, peIterate_apPrimeRules_one (enum := enum), apPrimeRules_zero (enum := enum)]
      refine (apPrimeRuleOne_vanishesOn_grid_iff ι I p₀).2 ?_
      rw [hread]
      exact hA
    have hall :=
      (peIterate_apPrimeRules_vanishesOn_iff (enum := enum) ι I hHF p₀ (m + 1) le_rfl).2 h0
    rw [apGrid_self] at hall
    have hdeg : (peIterate (apPrimeRules ι I enum) p₀ (m + 2)).totalDegree
        < Fintype.card F := by
      refine lt_of_le_of_lt (totalDegree_peIterate_apPrimeRules_le (enum := enum) ι I p₀
        ((totalDegree_gridExtend_le ι liftA).trans
          (Nat.mul_le_mul_left (m + 1) (Nat.sub_le _ _))) (m + 1)) ?_
      have hring :
          I.psiDeg * ((m + 1) * Fintype.card H) + (m + 1) * Fintype.card H
            = (I.psiDeg + 1) * (m + 1) * Fintype.card H := by
        ring
      rw [hring]
      exact hq
    exact eq_zero_of_forall_eval_eq_zero_of_totalDegree_lt _ hdeg
      (fun x => hall x (by simp))

end APPrimeEvolution

/-! ## Proposition 27 for `AP'` -/

section APPrimeProp27

variable {H : Type*} [Field H] [Fintype H]
  {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- If `|H| < |F|` and the `(m+2)`-nd iterate from `p₀` is zero, the `AP'` instance has an
`F`-valued satisfying assignment. Unlike `apPrimeInstance_reduces_to_pe`, no degree bound on
`p₀` is assumed. -/
theorem apPrimeAcceptsOver_of_peIterate_eq_zero (ι : H →+* F) (I : APPrimeInstance H m)
    (hHF : Fintype.card H < Fintype.card F) (p₀ : MvPolynomial (Fin (m + 1)) F)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι)
    (hzero : peIterate (apPrimeRules ι I enum) p₀ (m + 2) = 0) :
    I.AcceptsOver ι := by
  have hall : ∀ x ∈ Fintype.piFinset (apGrid ι (m + 1) (m + 1)),
      MvPolynomial.eval x (peIterate (apPrimeRules ι I enum) p₀ (m + 2)) = 0 := by
    intro x _
    rw [hzero]
    simp
  have h0 :=
    (peIterate_apPrimeRules_vanishesOn_iff (enum := enum) ι I hHF p₀ (m + 1) le_rfl).1 hall
  rw [apGrid_zero, peIterate_apPrimeRules_one (enum := enum), apPrimeRules_zero (enum := enum)] at h0
  exact ⟨_, (apPrimeRuleOne_vanishesOn_grid_iff ι I p₀).1 h0⟩

/-- The degree threshold `max (psiDeg * D) (D + |H|)`: when all inputs have total degree at most
`D ≥ (m+1)|H|`, every rule output has degree at most this
(`totalDegree_apPrimeRules_apply_le_uniform`). -/
def apPrimeUniformThreshold (I : APPrimeInstance H m) (D : ℕ) : ℕ :=
  max (I.psiDeg * D) (D + Fintype.card H)

omit [Fintype F] in
theorem totalDegree_apPrimeRules_apply_le_uniform (ι : H →+* F)
    (I : APPrimeInstance H m) (D : ℕ) (hmh : (m + 1) * Fintype.card H ≤ D)
    (p : ℕ → MvPolynomial (Fin (m + 1)) F)
    (hD : ∀ k, k ≤ m + 2 → (p k).totalDegree ≤ D) (i : Fin (m + 2))
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    (apPrimeRules ι I enum i (p (i : ℕ))).totalDegree ≤ apPrimeUniformThreshold I D := by
  refine Fin.cases ?_ ?_ i
  · have hlast : (apPrimeRhoLastHat ι I).totalDegree ≤ D :=
      (totalDegree_apPrimeRhoLastHat_le ι I).trans
        (le_trans (by
          have hpos : 0 < (m + 1) * Fintype.card H :=
            Nat.mul_pos (by omega) Fintype.card_pos
          omega) hmh)
    have h := totalDegree_ruleOnePrime_le (c := I.psiDeg) (e := D)
      (apPrimeThat ι I) (apPrimePsiHat ι I) (apPrimePaddedRhoHat ι I)
      (apPrimeRhoLastHat ι I) (p 0) (totalDegree_apPrimePsiHat_le ι I)
      ((totalDegree_apPrimeThat_le ι I).trans hmh) hlast (hD 0 (by omega))
    rw [show ((0 : Fin (m + 2)) : ℕ) = 0 from rfl, apPrimeRules_zero (enum := enum)]
    exact h.trans (le_max_left _ _)
  · intro j
    rw [apPrimeRules_succ (enum := enum)]
    have hval : ((j.succ : Fin (m + 2)) : ℕ) = (j : ℕ) + 1 := rfl
    rw [hval]
    have h := totalDegree_zeroAmplifyRule_le (gridOf ι) enum j
      (p ((j : ℕ) + 1))
    rw [card_gridOf] at h
    have h2 := hD ((j : ℕ) + 1) (by omega)
    exact (h.trans (by omega)).trans (le_max_right _ _)

/-- **Proposition 27 for `AP'`, soundness.** Let `p 0, …, p (m+2)` be polynomials of total
degree at most `D ≥ (m+1)|H|`. If each `p (i+1)` agrees with rule `i` applied to `p i` on more
than a `θ/|F|` fraction of `F^{m+1}`, and `p (m+2)` vanishes on more than a `θ/|F|` fraction,
where `θ = apPrimeUniformThreshold I D`, then the `AP'` instance has an `F`-valued satisfying
assignment. -/
theorem apPrimeProp27_soundness_uniform (ι : H →+* F) (I : APPrimeInstance H m)
    (hHF : Fintype.card H < Fintype.card F) (D : ℕ)
    (hmh : (m + 1) * Fintype.card H ≤ D)
    (p : ℕ → MvPolynomial (Fin (m + 1)) F)
    (hD : ∀ k, k ≤ m + 2 → (p k).totalDegree ≤ D)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι)
    (hstep : ∀ i : Fin (m + 2),
      ((apPrimeUniformThreshold I D : ℕ) : ℝ) / (Fintype.card F : ℝ)
        < Probability.eventProb (fun x : Fin (m + 1) → F =>
            MvPolynomial.eval x (p ((i : ℕ) + 1))
              = MvPolynomial.eval x (apPrimeRules ι I enum i (p (i : ℕ)))))
    (hzero : ((apPrimeUniformThreshold I D : ℕ) : ℝ) / (Fintype.card F : ℝ)
      < Probability.eventProb (fun x : Fin (m + 1) → F =>
          MvPolynomial.eval x (p (m + 2)) = 0)) :
    I.AcceptsOver ι := by
  have hDθ : D ≤ apPrimeUniformThreshold I D :=
    le_trans (by omega) (le_max_right _ _)
  have hEq : ∀ i : Fin (m + 2),
      p ((i : ℕ) + 1) = apPrimeRules ι I enum i (p (i : ℕ)) := by
    intro i
    refine eq_of_totalDegree_sub_le_of_eventProb_lt _ _ ?_ (hstep i)
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    have h1 := hD ((i : ℕ) + 1) (by omega)
    have h2 := totalDegree_apPrimeRules_apply_le_uniform (enum := enum) ι I D hmh p hD i
    exact max_le (h1.trans hDθ) h2
  have hchain : ∀ k, k ≤ m + 2 → p k = peIterate (apPrimeRules ι I enum) (p 0) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hk' : k < m + 2 := by omega
        have hstepk := hEq ⟨k, hk'⟩
        rw [show ((⟨k, hk'⟩ : Fin (m + 2)) : ℕ) = k from rfl] at hstepk
        rw [hstepk, ih (by omega), peIterate_succ _ _ hk']
  have hlast : p (m + 2) = 0 := by
    refine eq_zero_of_totalDegree_le_of_eventProb_lt _ ?_ hzero
    exact (hD (m + 2) le_rfl).trans hDθ
  refine apPrimeAcceptsOver_of_peIterate_eq_zero (enum := enum) ι I hHF (p 0) ?_
  rw [← hchain (m + 2) le_rfl]
  exact hlast

/-- **Proposition 27 for `AP'`, completeness.** If `(psiDeg + 1)(m+1)|H| < |F|` and the
instance is satisfiable, some `p₀` of degree at most `(m+1)|H|` has all iterates of degree at
most `(psiDeg + 1)(m+1)|H|` and `(m+2)`-nd iterate zero. -/
theorem apPrimeProp27_completeness (ι : H →+* F) (I : APPrimeInstance H m)
    (hq : (I.psiDeg + 1) * (m + 1) * Fintype.card H < Fintype.card F)
    (hI : I.Accepts)
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    ∃ p₀ : MvPolynomial (Fin (m + 1)) F,
      p₀.totalDegree ≤ (m + 1) * Fintype.card H ∧
      (∀ k ≤ m + 1, (peIterate (apPrimeRules ι I enum) p₀ (k + 1)).totalDegree
        ≤ (I.psiDeg + 1) * (m + 1) * Fintype.card H) ∧
      peIterate (apPrimeRules ι I enum) p₀ (m + 2) = 0 := by
  obtain ⟨p₀, hdeg, hzero⟩ :=
    (apPrimeInstance_reduces_to_pe (enum := enum) ι I hq).2 (I.acceptsOver_of_accepts ι hI)
  refine ⟨p₀, hdeg, fun k hk => ?_, hzero⟩
  refine (totalDegree_peIterate_apPrimeRules_le (enum := enum) ι I p₀ hdeg k).trans ?_
  have hkh : k * Fintype.card H ≤ (m + 1) * Fintype.card H :=
    Nat.mul_le_mul_right _ hk
  have hring : (I.psiDeg + 1) * (m + 1) * Fintype.card H
      = I.psiDeg * ((m + 1) * Fintype.card H) + (m + 1) * Fintype.card H := by
    ring
  omega

end APPrimeProp27

end

end
end PCP.HarshaSudan
