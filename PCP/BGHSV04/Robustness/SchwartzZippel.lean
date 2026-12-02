import PCP.BGHSV04.Verifier.ZeroQueries
import PCP.BGHSV04.LowDegree.Distance
import Probability.Average.Fubini
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Schwartz–Zippel and axis-parallel line sampling at general ambient dimension

Section 8.1 of the paper says of Claims 8.2, 8.3 and 8.4:

> The key point to be noted is that the checks made by each of these tests are in the form of
> polynomial identities.  Hence, if the functions read by these tests are close to being
> polynomials, then it follows from the Schwartz–Zippel Lemma that the inputs read by these tests
> either satisfy these polynomial identities or are in fact far from satisfying them.

At ambient dimension one Schwartz–Zippel is not needed: a polynomial in one variable of degree `d`
has at most `d` roots, and a canonical line is the whole domain, so "restricted to a random line"
and "on the whole domain" coincide.  Neither shortcut is available at `m ≥ 2`.  This file proves
the general-dimension facts:

* `eventProb_eval_eq_zero_le_totalDegree`: the paper's `κmd/|F|` root bound, in
  `Probability.eventProb` form, from mathlib's `MvPolynomial.schwartz_zippel_totalDegree`;
  and `relativeDistance_eval_zero_ge_of_ne_zero`, its form in Claim 8.2,
  `Δ(P̂_{i,m}, 0) ≥ 1 - κmd/|F|`.
* `axisLineEquiv` and `avg_axisLine_relativeDistance_eq`: the `j`-th axis-parallel lines
  partition `F^m`, so the expected distance on a random line equals the global distance.  Claim
  8.4's displayed calculation
  `½·E_L[1 - κd/|F| - Δ(P|_L, P̂|_L) - Δ(P'|_L, P̂'|_L)] - Pr_L[…]` uses this identity to convert
  the global `8ε` closeness hypotheses into the averaged closeness that
  `zeroPropagationQuery_expectedDistance_ge_accepts` assumes.
* `eventProb_axisLine_forall_eval_zero_le`: the subtracted term `Pr_L[…]` of that calculation;
  a nonzero polynomial restricts to the zero function on at most a `totalDegree/|F|` fraction of
  the axis-parallel lines.

These are statements about `MvPolynomial (Fin d) F` and the set of line bases `axisLineBase F d j`
alone.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-! ### Indicator form of `eventProb` -/

/-- `Probability.eventProb` is the uniform average of the event's real indicator.
(`Probability.eventProb` is defined this way, but through a `classical` block, so the equation does
not hold by `rfl` at an arbitrary `DecidablePred` instance.) -/
theorem eventProb_eq_avg_indicator {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E = Probability.avg (fun ω : Ω => if E ω then (1 : ℝ) else 0) := by
  classical
  unfold Probability.eventProb Probability.avg
  congr 1
  refine Finset.sum_congr rfl ?_
  intro ω _
  by_cases h : E ω <;> simp [h]

/-! ### Relative distance as an event probability -/

/-- Relative Hamming distance is the probability of pointwise disagreement.  The univariate
special case is `relativeDistance_eq_eventProb_eval_ne`. -/
theorem relativeDistance_eq_eventProb_ne
    {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    (a b : Word Index Alphabet) :
    relativeDistance a b = Probability.eventProb (fun i : Index => a i ≠ b i) := by
  unfold relativeDistance hammingDistance
  rw [Probability.eventProb_eq_filter_card_div (fun i : Index => a i ≠ b i)]
  simp

/-! ### Schwartz–Zippel -/

/-- **The Schwartz–Zippel lemma in `eventProb` form.**

A nonzero polynomial of total degree `D` in `d` variables vanishes at a uniformly random point of
`F^d` with probability at most `D/|F|`.  This is the bound the paper writes as `κmd/|F|` in
Claims 8.2, 8.3 and 8.4. -/
theorem eventProb_eval_eq_zero_le_totalDegree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    {p : MvPolynomial (Fin d) F} (hp : p ≠ 0) :
    Probability.eventProb (fun x : Fin d → F => MvPolynomial.eval x p = 0) ≤
      (p.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ] at hsz
  have hcastLemma : ∀ A D q : ℕ,
      ((A : ℚ≥0) / ((q : ℚ≥0) ^ d) ≤ (D : ℚ≥0) / (q : ℚ≥0)) →
      (A : ℝ) / ((q : ℝ) ^ d) ≤ (D : ℝ) / (q : ℝ) := by
    intro A D q h
    have h2 : ((((A : ℚ≥0) / ((q : ℚ≥0) ^ d)) : ℚ≥0) : ℝ) ≤
        ((((D : ℚ≥0) / (q : ℚ≥0)) : ℚ≥0) : ℝ) := NNRat.cast_le.mpr h
    push_cast at h2
    exact h2
  have hreal := hcastLemma _ _ _ hsz
  rw [Probability.eventProb_eq_filter_card_div]
  have hcard : Fintype.card (Fin d → F) = Fintype.card F ^ d := by
    simp
  rw [hcard]
  push_cast
  refine le_trans (le_of_eq ?_) (by simpa [Finset.card_univ] using hreal)
  congr

/-- **The Schwartz–Zippel step of Claim 8.2 at general ambient dimension.**

A nonzero polynomial of total degree `D` is `(1 - D/|F|)`-far from the zero function.  At `m = 1`
this is the univariate root count; at `m ≥ 2` it is Schwartz–Zippel. -/
theorem relativeDistance_eval_zero_ge_of_ne_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    {p : MvPolynomial (Fin d) F} (hp : p ≠ 0) :
    1 - (p.totalDegree : ℝ) / (Fintype.card F : ℝ) ≤
      relativeDistance (fun x : Fin d → F => MvPolynomial.eval x p) (fun _ => 0) := by
  classical
  have hne : relativeDistance (fun x : Fin d → F => MvPolynomial.eval x p) (fun _ => 0) =
      Probability.eventProb (fun x : Fin d → F => MvPolynomial.eval x p ≠ 0) :=
    relativeDistance_eq_eventProb_ne _ _
  have hcompl : Probability.eventProb (fun x : Fin d → F => ¬ (MvPolynomial.eval x p = 0)) =
      1 - Probability.eventProb (fun x : Fin d → F => MvPolynomial.eval x p = 0) :=
    Probability.eventProb_not_eq_one_sub _
  have hzero := eventProb_eval_eq_zero_le_totalDegree (p := p) hp
  rw [hne]
  have hne' : Probability.eventProb (fun x : Fin d → F => MvPolynomial.eval x p ≠ 0) =
      1 - Probability.eventProb (fun x : Fin d → F => MvPolynomial.eval x p = 0) := hcompl
  rw [hne']
  linarith

/-! ### Axis-parallel lines partition the ambient space -/

/-- **The `j`-th axis-parallel lines partition `F^d`.**

`axisLineBase F d j` is the set of points whose `j`-th coordinate is zero, and
`axisLinePoint j base t = Function.update base j t`, so `(base, t)` is a point of `F^d` together
with the line through it in direction `j`.  This bijection turns "average over a random
axis-parallel line, then over a random point of it" into "average over a random point of `F^d`";
it is the general-`m` counterpart of the fact that at `m = 1` a canonical line is the whole
domain. -/
def axisLineEquiv (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (j : Fin d) :
    (axisLineBase F d j × F) ≃ (Fin d → F) where
  toFun := fun q => axisLinePoint j q.1 q.2
  invFun := fun x => (⟨Function.update x j 0, by simp⟩, x j)
  left_inv := by
    rintro ⟨⟨base, hbase⟩, t⟩
    have hval : Function.update (Function.update base j t) j (0 : F) = base := by
      rw [Function.update_idem, ← hbase, Function.update_eq_self]
    refine Prod.ext ?_ ?_
    · exact Subtype.ext (by simpa [axisLinePoint] using hval)
    · simp [axisLinePoint]
  right_inv := by
    intro x
    funext q
    by_cases hq : q = j
    · subst hq
      simp [axisLinePoint]
    · simp [axisLinePoint, Function.update_of_ne hq]

@[simp]
theorem axisLineEquiv_apply (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (j : Fin d)
    (q : axisLineBase F d j × F) :
    axisLineEquiv F j q = axisLinePoint j q.1 q.2 := rfl

/-- Sampling a random axis-parallel line and then a random point on it is the same as sampling a
random ambient point. -/
theorem eventProb_axisLine_prod_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (j : Fin d)
    (E : (Fin d → F) → Prop) :
    Probability.eventProb (fun q : axisLineBase F d j × F => E (axisLinePoint j q.1 q.2)) =
      Probability.eventProb E :=
  Probability.eventProb_equiv (axisLineEquiv F j) _ E (fun _ => Iff.rfl)

/-- The same statement at the level of uniform averages of an arbitrary real function. -/
theorem avg_axisLine_prod_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (j : Fin d)
    (f : (Fin d → F) → ℝ) :
    Probability.avg (fun base : axisLineBase F d j =>
        Probability.avg (fun t : F => f (axisLinePoint j base t))) =
      Probability.avg f := by
  classical
  have hne : Nonempty (axisLineBase F d j) := ⟨⟨fun _ => 0, by simp⟩⟩
  have hFne : Nonempty F := ⟨0⟩
  rw [← Probability.avg_prod_eq_avg_avg (fun (base : axisLineBase F d j) (t : F) =>
    f (axisLinePoint j base t))]
  exact Probability.avg_equiv (axisLineEquiv F j) f

/-- **Expected line distance equals global distance.**

Claim 8.4 uses this identity to convert the global closeness hypotheses
`Δ(P^{(b)}_{i,j}, P̂^{(b)}_{i,j}) ≤ 8ε` into the averaged form `E_L[Δ(P|_L, P̂|_L)] ≤ 8ε` assumed
by `zeroPropagationQuery_expectedDistance_ge_accepts`.  At `m = 1` it is trivial (there is one
line and it is the whole domain); at `m ≥ 2` it is the partition property of `axisLineEquiv`. -/
theorem avg_axisLine_relativeDistance_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (j : Fin d)
    (f g : (Fin d → F) → F) :
    Probability.avg (fun base : axisLineBase F d j =>
        relativeDistance (fun t : F => f (axisLinePoint j base t))
          (fun t : F => g (axisLinePoint j base t))) =
      relativeDistance f g := by
  classical
  have hline : ∀ base : axisLineBase F d j,
      relativeDistance (fun t : F => f (axisLinePoint j base t))
          (fun t : F => g (axisLinePoint j base t)) =
        Probability.avg (fun t : F =>
          if f (axisLinePoint j base t) ≠ g (axisLinePoint j base t) then (1 : ℝ) else 0) := by
    intro base
    rw [relativeDistance_eq_eventProb_ne, eventProb_eq_avg_indicator]
  have hglobal : relativeDistance f g =
      Probability.avg (fun x : Fin d → F => if f x ≠ g x then (1 : ℝ) else 0) := by
    rw [relativeDistance_eq_eventProb_ne, eventProb_eq_avg_indicator]
  simp only [hline]
  rw [hglobal]
  exact avg_axisLine_prod_eq j (fun x => if f x ≠ g x then (1 : ℝ) else 0)

/-- **The subtracted term `Pr_L[…]` of Claim 8.4, at general ambient dimension.**

A nonzero polynomial restricts to the zero function on at most a `totalDegree/|F|` fraction of
the `j`-th axis-parallel lines: if the restriction vanishes on the whole line, it vanishes at a
uniformly random point of that line, and the pair (line, point) is a uniformly random point of
`F^d` by `axisLineEquiv`. -/
theorem eventProb_axisLine_forall_eval_zero_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (j : Fin d)
    {p : MvPolynomial (Fin d) F} (hp : p ≠ 0) :
    Probability.eventProb (fun base : axisLineBase F d j =>
        ∀ t : F, MvPolynomial.eval (axisLinePoint j base t) p = 0) ≤
      (p.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hFne : Nonempty F := ⟨0⟩
  have hle : Probability.eventProb (fun base : axisLineBase F d j =>
        ∀ t : F, MvPolynomial.eval (axisLinePoint j base t) p = 0) ≤
      Probability.avg (fun base : axisLineBase F d j =>
        Probability.avg (fun t : F =>
          if MvPolynomial.eval (axisLinePoint j base t) p = 0 then (1 : ℝ) else 0)) := by
    rw [eventProb_eq_avg_indicator]
    refine Probability.avg_le_avg ?_
    intro base
    by_cases hall : ∀ t : F, MvPolynomial.eval (axisLinePoint j base t) p = 0
    · have hone : (fun t : F =>
          if MvPolynomial.eval (axisLinePoint j base t) p = 0 then (1 : ℝ) else 0) =
          fun _ : F => (1 : ℝ) := by
        funext t
        simp [hall t]
      rw [hone, Probability.avg_const]
      simp [hall]
    · simp only [hall, ite_false]
      refine Probability.avg_nonneg ?_
      intro t
      by_cases ht : MvPolynomial.eval (axisLinePoint j base t) p = 0 <;> simp [ht]
  refine hle.trans ?_
  rw [avg_axisLine_prod_eq j
    (fun x : Fin d → F => if MvPolynomial.eval x p = 0 then (1 : ℝ) else 0),
    ← eventProb_eq_avg_indicator]
  exact eventProb_eval_eq_zero_le_totalDegree hp

end

end
end PCP.BGHSV04
