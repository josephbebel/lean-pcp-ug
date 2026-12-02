import PCP.BGHSV04.Robustness.SchwartzZippel
import PCP.BGHSV04.Robustness.Claim84
import PCP.BGHSV04.Verifier.LinePolynomial
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Claim 8.4 in general ambient dimension

Claim 8.4 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity*, is the
robustness of the Zero Propagation Test.  `zeroPropagationFieldView_distance_ge_claim84_at` is its
`m = 1` form: there the sampled `j`-th axis-parallel line is the whole domain, so the global
`8ε`-closeness hypotheses are the line hypotheses, and the paper's `Pr_L[…]` subtrahend is absent.
Neither simplification holds for `m ≥ 2`.

The robustness lemma `zeroPropagationQuery_expectedDistance_ge_accepts` is already
dimension-free: it works over an abstract finite line index `Ω` and assumes averaged closeness and
an upper bound on the probability that the Equation-(4) identity holds on the sampled line.  These
are the two quantities of the paper's calculation

```
½ · E_L[1 - κd/|F| - Δ(P|_L, P̂|_L) - Δ(P'|_L, P̂'|_L)] - Pr_L[P̂|_L ≡ Σ_k P̂'(…h_k…) x_j^k|_L]
```

This file provides them in general ambient dimension and proves the claim:

* `mvZeroPropagationInterpolant`: the right-hand side of Equation (4) as a multivariate
  polynomial, `Σ_{k<|H|} P(…, h_k, …) · x_j^k`, with its evaluation formula and the total-degree
  bound `deg P + |H|`;
* `mvAxisLineRestriction`: the univariate restriction of a multivariate polynomial to a `j`-th
  axis-parallel line (`canonicalLineRestriction` at direction `Pi.single j 1`), with its evaluation
  formula and `natDegree ≤ totalDegree`;
* `zeroPropagationAxisLineView`: the two-line Zero-Propagation query view read off one
  axis-parallel line, the view `bundledPhysicalGeneralZeroPropagationAccepts` reads; and
* `zeroPropagation_avg_axisLineDistance_ge_claim84`: Claim 8.4, with the paper's constant
  `(1 - 19ε)/2` and the same normalization `|Fin 2 × F| / |zeroPropagationQueryIndex F h|` as the
  `m = 1` statement.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-! ### Substituting a constant for one variable -/

/-- Substitute the constant `c` for the variable `X j`, leaving every other variable alone. -/
def mvSubstConst {F : Type*} [CommRing F] {d : ℕ} (j : Fin d) (c : F)
    (p : MvPolynomial (Fin d) F) : MvPolynomial (Fin d) F :=
  MvPolynomial.bind₁ (fun i => if i = j then MvPolynomial.C c else MvPolynomial.X i) p

theorem eval_mvSubstConst {F : Type*} [CommRing F] {d : ℕ} (j : Fin d) (c : F)
    (p : MvPolynomial (Fin d) F) (x : Fin d → F) :
    MvPolynomial.eval x (mvSubstConst j c p) =
      MvPolynomial.eval (Function.update x j c) p := by
  classical
  rw [mvSubstConst]
  have h := MvPolynomial.aeval_bind₁ (R := F) (S := F)
    (f := x) (g := fun i => if i = j then MvPolynomial.C c else MvPolynomial.X i) (φ := p)
  have hpoint : (fun i : Fin d =>
      MvPolynomial.eval x (if i = j then MvPolynomial.C c else MvPolynomial.X i)) =
      Function.update x j c := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp
    · simp [hi]
  calc MvPolynomial.eval x
        (MvPolynomial.bind₁ (fun i => if i = j then MvPolynomial.C c else MvPolynomial.X i) p)
      = MvPolynomial.eval
          (fun i : Fin d =>
            MvPolynomial.eval x (if i = j then MvPolynomial.C c else MvPolynomial.X i)) p := h
    _ = MvPolynomial.eval (Function.update x j c) p := by rw [hpoint]

theorem mvTotalDegree_X_le {F : Type*} [CommRing F] {d : ℕ} (i : Fin d) :
    (MvPolynomial.X i : MvPolynomial (Fin d) F).totalDegree ≤ 1 := by
  classical
  have hX : (MvPolynomial.X i : MvPolynomial (Fin d) F) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  rw [hX]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  simp

/-- Substituting polynomials of total degree at most one for the variables does not increase the
total degree. -/
theorem totalDegree_bind₁_le_of_totalDegree_le_one
    {F : Type*} [CommRing F] {d : ℕ}
    (σ : Fin d → MvPolynomial (Fin d) F) (hσ : ∀ i, (σ i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin d) F) :
    (MvPolynomial.bind₁ σ p).totalDegree ≤ p.totalDegree := by
  classical
  have hrw : MvPolynomial.bind₁ σ p =
      ∑ s ∈ p.support,
        MvPolynomial.C ((p).coeff (s)) * ∏ i ∈ s.support, σ i ^ s i := by
    rw [MvPolynomial.bind₁, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    rfl
  rw [hrw]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro s hs
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ i ∈ s.support, (σ i ^ s i).totalDegree ≤ s i := by
    intro i _
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    calc s i * (σ i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hσ i)
      _ = s i := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  exact MvPolynomial.le_totalDegree hs

theorem totalDegree_mvSubstConst_le {F : Type*} [CommRing F] {d : ℕ} (j : Fin d) (c : F)
    (p : MvPolynomial (Fin d) F) :
    (mvSubstConst j c p).totalDegree ≤ p.totalDegree := by
  classical
  refine totalDegree_bind₁_le_of_totalDegree_le_one _ ?_ p
  intro i
  by_cases hi : i = j
  · simp [hi, MvPolynomial.totalDegree_C]
  · simp only [hi, ite_false]
    exact mvTotalDegree_X_le i

/-! ### The multivariate zero-propagation interpolant -/

/-- **The right-hand side of Equation (4) as a multivariate polynomial**:
`Σ_{k < |H|} P(…, h_k, …) · x_j^k`.  `zeroPropagationEquation nodes j p q` says that `q` is the
evaluation of this polynomial. -/
def mvZeroPropagationInterpolant {F : Type*} [CommRing F] {d h : ℕ}
    (j : Fin d) (nodes : Fin h → F) (p : MvPolynomial (Fin d) F) : MvPolynomial (Fin d) F :=
  ∑ k : Fin h, mvSubstConst j (nodes k) p * MvPolynomial.X j ^ (k : ℕ)

theorem eval_mvZeroPropagationInterpolant {F : Type*} [CommRing F] {d h : ℕ}
    (j : Fin d) (nodes : Fin h → F) (p : MvPolynomial (Fin d) F) (x : Fin d → F) :
    MvPolynomial.eval x (mvZeroPropagationInterpolant j nodes p) =
      ∑ k : Fin h, MvPolynomial.eval (Function.update x j (nodes k)) p * (x j) ^ (k : ℕ) := by
  rw [mvZeroPropagationInterpolant, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_mul, eval_mvSubstConst, map_pow, MvPolynomial.eval_X]

theorem totalDegree_mvZeroPropagationInterpolant_le {F : Type*} [CommRing F] {d h : ℕ}
    (j : Fin d) (nodes : Fin h → F) (p : MvPolynomial (Fin d) F) :
    (mvZeroPropagationInterpolant j nodes p).totalDegree ≤ p.totalDegree + h := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro k _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (mvSubstConst j (nodes k) p).totalDegree ≤ p.totalDegree :=
    totalDegree_mvSubstConst_le j (nodes k) p
  have h2 : ((MvPolynomial.X j : MvPolynomial (Fin d) F) ^ (k : ℕ)).totalDegree ≤ h := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hX : (MvPolynomial.X j : MvPolynomial (Fin d) F).totalDegree ≤ 1 :=
      mvTotalDegree_X_le j
    calc (k : ℕ) * (MvPolynomial.X j : MvPolynomial (Fin d) F).totalDegree ≤ (k : ℕ) * 1 :=
          Nat.mul_le_mul_left _ hX
      _ = (k : ℕ) := by ring
      _ ≤ h := le_of_lt k.2
  omega

/-! ### Restriction to an axis-parallel line -/

/-- The direction vector of the `j`-th axis-parallel lines. -/
def axisLineDirection (F : Type*) [Zero F] [One F] {d : ℕ} (j : Fin d) : Fin d → F :=
  fun i => if i = j then 1 else 0

/-- The point `axisLinePoint j base t` is the affine-line point with base `base` and direction
`axisLineDirection F j`. -/
theorem axisLinePoint_eq_affine {F : Type*} [Field F] {d : ℕ} (j : Fin d)
    (base : axisLineBase F d j) (t : F) :
    (fun i => base.1 i + t * axisLineDirection F j i) = axisLinePoint j base t := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [axisLinePoint, axisLineDirection, base.2]
  · simp [axisLinePoint, axisLineDirection, hi]

/-- The univariate restriction of a multivariate polynomial to a `j`-th axis-parallel line. -/
def mvAxisLineRestriction {F : Type*} [Field F] {d : ℕ} (j : Fin d)
    (base : axisLineBase F d j) (p : MvPolynomial (Fin d) F) : Polynomial F :=
  canonicalLineRestriction base.1 (axisLineDirection F j) p

theorem mvAxisLineRestriction_eval {F : Type*} [Field F] {d : ℕ} (j : Fin d)
    (base : axisLineBase F d j) (p : MvPolynomial (Fin d) F) (t : F) :
    (mvAxisLineRestriction j base p).eval t =
      MvPolynomial.eval (axisLinePoint j base t) p := by
  rw [mvAxisLineRestriction, canonicalLineRestriction_eval, axisLinePoint_eq_affine]
  rfl

theorem mvAxisLineRestriction_natDegree_le
    {F : Type*} [Field F] {d : ℕ} (j : Fin d)
    (base : axisLineBase F d j) (p : MvPolynomial (Fin d) F) :
    (mvAxisLineRestriction j base p).natDegree ≤ p.totalDegree :=
  canonicalLineRestriction_natDegree_le base.1 (axisLineDirection F j) p

/-! ### The Zero-Propagation view of one axis-parallel line -/

/-- The local view of the Robust Zero Propagation Test (§8.2), read off one `j`-th axis-parallel
line: side `1` is the previous stage, side `0` the current stage, and the `|H|` node reads belong
to the previous stage.  This is the view `bundledPhysicalGeneralZeroPropagationAccepts` reads in
the general-`m` verifier. -/
def zeroPropagationAxisLineView {F : Type*} [Field F] [DecidableEq F] {d h : ℕ}
    (j : Fin d) (nodes : Fin h → F)
    (previous current : (Fin d → F) → F) (base : axisLineBase F d j) :
    zeroPropagationQueryIndex F h → F :=
  fun q =>
    match q with
    | Sum.inl q => if q.1 = 0 then current (axisLinePoint j base q.2)
        else previous (axisLinePoint j base q.2)
    | Sum.inr k => previous (axisLinePoint j base (nodes k))

set_option maxHeartbeats 1000000 in
/-- **Claim 8.4 in general ambient dimension** (§8.1 of the paper).

If the two consecutive stage tables are `8ε`-close to polynomials of total degree at most
`correctedDegree`, these polynomials violate Equation (4) as polynomials, `lineDegree ≤
correctedDegree` and `(correctedDegree + h)/|F| ≤ ε`, then the expected distance of the view
`zeroPropagationAxisLineView` from acceptance by the Zero Propagation Test, over a uniformly random
`j`-th axis-parallel line, is at least
`(|Fin 2 × F| / |zeroPropagationQueryIndex F h|) · (1 - 19ε)/2`.  The local line predicate uses the
paper's degree `lineDegree`; the corrected polynomials may have the larger total degree
`correctedDegree`.

For `m = 1` this is `zeroPropagationFieldView_distance_ge_claim84_at`, where there is one line, the
whole domain, and the `Pr_L[…]` subtrahend vanishes.  The two general-`m` ingredients are
`avg_axisLine_relativeDistance_eq` (the expected line distance equals the global distance) and
`eventProb_axisLine_forall_eval_zero_le` (Schwartz–Zippel along the lines). -/
theorem zeroPropagation_avg_axisLineDistance_ge_claim84
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d h lineDegree correctedDegree : ℕ} {ε : ℝ}
    (j : Fin d) (nodes : Fin h → F)
    (previous current : (Fin d → F) → F)
    (Pprev Pcurr : MvPolynomial (Fin d) F)
    (hdegPrev : Pprev.totalDegree ≤ correctedDegree)
    (hdegCurr : Pcurr.totalDegree ≤ correctedDegree)
    (hlineDegree : lineDegree ≤ correctedDegree)
    (hclosePrev : relativeDistance previous (fun x => MvPolynomial.eval x Pprev) ≤ 8 * ε)
    (hcloseCurr : relativeDistance current (fun x => MvPolynomial.eval x Pcurr) ≤ 8 * ε)
    (hviolate : Pcurr ≠ mvZeroPropagationInterpolant j nodes Pprev)
    (hroot : ((correctedDegree + h : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    ((Fintype.card (Fin 2 × F) : ℝ) /
        (Fintype.card (zeroPropagationQueryIndex F h) : ℝ)) * ((1 - 19 * ε) / 2) ≤
      Probability.avg (fun base : axisLineBase F d j =>
        distanceToCode
          {w : zeroPropagationQueryIndex F h → F |
            zeroPropagationQueryAccepts lineDegree nodes
              (fun t : F => w (Sum.inl ((1 : Fin 2), t)))
              (fun t : F => w (Sum.inl ((0 : Fin 2), t)))
              (fun k : Fin h => w (Sum.inr k))}
          (zeroPropagationAxisLineView j nodes previous current base)) := by
  classical
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hbase : Nonempty (axisLineBase F d j) := ⟨⟨fun _ => 0, by simp⟩⟩
  set Ω := axisLineBase F d j with hΩ
  set pprev : Ω → Polynomial F := fun base => mvAxisLineRestriction j base Pprev with hpprev
  set pcurrent : Ω → Polynomial F := fun base => mvAxisLineRestriction j base Pcurr with hpcurrent
  set previousLine : Ω → F → F := fun base t => previous (axisLinePoint j base t) with hprevLine
  set currentLine : Ω → F → F := fun base t => current (axisLinePoint j base t) with hcurrLine
  -- the two averaged closeness hypotheses, from the global ones
  have hclosePrevAvg :
      Probability.avg (fun base : Ω =>
        relativeDistance (previousLine base) (fun t => (pprev base).eval t)) ≤ 8 * ε := by
    have hrw : (fun base : Ω =>
        relativeDistance (previousLine base) (fun t => (pprev base).eval t)) =
        fun base : Ω =>
          relativeDistance (fun t : F => previous (axisLinePoint j base t))
            (fun t : F => MvPolynomial.eval (axisLinePoint j base t) Pprev) := by
      funext base
      simp only [hprevLine, hpprev]
      congr 1
      funext t
      exact mvAxisLineRestriction_eval j base Pprev t
    rw [hrw, avg_axisLine_relativeDistance_eq j previous
      (fun x => MvPolynomial.eval x Pprev)]
    exact hclosePrev
  have hcloseCurrAvg :
      Probability.avg (fun base : Ω =>
        relativeDistance (currentLine base) (fun t => (pcurrent base).eval t)) ≤ 8 * ε := by
    have hrw : (fun base : Ω =>
        relativeDistance (currentLine base) (fun t => (pcurrent base).eval t)) =
        fun base : Ω =>
          relativeDistance (fun t : F => current (axisLinePoint j base t))
            (fun t : F => MvPolynomial.eval (axisLinePoint j base t) Pcurr) := by
      funext base
      simp only [hcurrLine, hpcurrent]
      congr 1
      funext t
      exact mvAxisLineRestriction_eval j base Pcurr t
    rw [hrw, avg_axisLine_relativeDistance_eq j current
      (fun x => MvPolynomial.eval x Pcurr)]
    exact hcloseCurr
  -- the identity event: it is the vanishing of a fixed nonzero polynomial along the line
  set R : MvPolynomial (Fin d) F := Pcurr - mvZeroPropagationInterpolant j nodes Pprev with hR
  have hRne : R ≠ 0 := sub_ne_zero_of_ne hviolate
  have hRdeg : R.totalDegree ≤ correctedDegree + h := by
    have hneg : (-(mvZeroPropagationInterpolant j nodes Pprev)).totalDegree ≤
        (mvZeroPropagationInterpolant j nodes Pprev).totalDegree := by
      simp
    have hsum : R.totalDegree ≤
        max Pcurr.totalDegree (-(mvZeroPropagationInterpolant j nodes Pprev)).totalDegree := by
      rw [hR, sub_eq_add_neg]
      exact MvPolynomial.totalDegree_add _ _
    have hint : (mvZeroPropagationInterpolant j nodes Pprev).totalDegree ≤ correctedDegree + h :=
      (totalDegree_mvZeroPropagationInterpolant_le j nodes Pprev).trans (by omega)
    omega
  have hidentityEvent : ∀ base : Ω,
      (∀ t : F, (pcurrent base).eval t =
        (zeroPropagationInterpolant (pprev base) nodes).eval t) →
      ∀ t : F, MvPolynomial.eval (axisLinePoint j base t) R = 0 := by
    intro base hall t
    have hx : (axisLinePoint j base t) j = t := by
      simp [axisLinePoint]
    have hupd : ∀ k : Fin h,
        Function.update (axisLinePoint j base t) j (nodes k) =
          axisLinePoint j base (nodes k) := by
      intro k
      simp [axisLinePoint, Function.update_idem]
    have hleft : (pcurrent base).eval t =
        MvPolynomial.eval (axisLinePoint j base t) Pcurr :=
      mvAxisLineRestriction_eval j base Pcurr t
    have hright : (zeroPropagationInterpolant (pprev base) nodes).eval t =
        MvPolynomial.eval (axisLinePoint j base t)
          (mvZeroPropagationInterpolant j nodes Pprev) := by
      rw [eval_zeroPropagationInterpolant, eval_mvZeroPropagationInterpolant, hx]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hupd k]
      congr 1
      exact mvAxisLineRestriction_eval j base Pprev (nodes k)
    have := hall t
    rw [hleft, hright] at this
    rw [hR]
    simp only [map_sub]
    rw [this]
    ring
  have hidentity : Probability.eventProb (fun base : Ω =>
      ∀ t : F, (pcurrent base).eval t =
        (zeroPropagationInterpolant (pprev base) nodes).eval t) ≤ ε := by
    refine le_trans (Probability.eventProb_mono hidentityEvent) ?_
    refine le_trans (eventProb_axisLine_forall_eval_zero_le j hRne) ?_
    refine le_trans ?_ hroot
    exact div_le_div_of_nonneg_right (by exact_mod_cast hRdeg) hFpos.le
  -- the dimension-free robustness lemma
  have hcore := zeroPropagationQuery_expectedDistance_ge_accepts (F := F) (Ω := Ω)
    (h := h) lineDegree correctedDegree nodes
    (zeroPropagationAxisLineView j nodes previous current)
    previousLine currentLine pprev pcurrent
    (ε := 8 * ε) (η := ε)
    (fun base t => by simp [zeroPropagationAxisLineView, hprevLine])
    (fun base t => by simp [zeroPropagationAxisLineView, hcurrLine])
    (fun base => (mvAxisLineRestriction_natDegree_le j base Pprev).trans hdegPrev)
    (fun base => (mvAxisLineRestriction_natDegree_le j base Pcurr).trans hdegCurr)
    hlineDegree
    hclosePrevAvg hcloseCurrAvg hidentity
  refine le_trans ?_ hcore
  have hratio : (0 : ℝ) ≤ (Fintype.card (Fin 2 × F) : ℝ) /
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hratio
  have hDbound : (correctedDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε := by
    refine le_trans ?_ hroot
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right correctedDegree h) hFpos.le
  linarith

end

end
end PCP.BGHSV04
