import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import PCP.DFKRS.Extensions.Linearization

/-!
# DFKRS Claim 5.21: the linearization verifier

The linearization verifier of Dinur–Fischer–Kindler–Raz–Safra (Section 5) compares the two
polynomials `G(t,y) = g(t y)` and `H(t,y) = t g(y)`, of degrees at most `2 * r` and `r + 1`.
If they are different polynomials, Schwartz–Zippel bounds their agreement fraction. If they are
equal, comparing coefficients shows that `g` is homogeneous of degree one.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### The two comparison polynomials -/

/-- The polynomial substituted for an old coordinate in `g(t y)`. -/
def linearizationScaleSubstitution {d : ℕ} (i : Fin d) :
    MvPolynomial (Fin (d + 1)) F :=
  MvPolynomial.X (R := F) (0 : Fin (d + 1)) *
    MvPolynomial.X (R := F) i.succ

/-- The exponent obtained from a monomial after the substitution `y ↦ t y`. -/
def linearizationScaleExponent {d : ℕ} (m : Fin d →₀ ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.cons (Finsupp.degree m) m

/-- The polynomial `g(t y)`, written by its monomial expansion. -/
def linearizationScalePolynomial {d : ℕ} (p : MvPolynomial (Fin d) F) :
    MvPolynomial (Fin (d + 1)) F :=
  MvPolynomial.aeval
    (fun i : Fin d => linearizationScaleSubstitution (F := F) i) p

/-- The polynomial `t g(y)`, written with the distinguished variable first. -/
def linearizationScalarPolynomial {d : ℕ} (p : MvPolynomial (Fin d) F) :
    MvPolynomial (Fin (d + 1)) F :=
  ∑ m ∈ p.support,
    MvPolynomial.monomial (Finsupp.cons 1 m) ((p).coeff (m))

omit [Fintype F] [DecidableEq F] in
theorem linearizationScaleSubstitution_totalDegree_le {d : ℕ} (i : Fin d) :
    (linearizationScaleSubstitution (F := F) i).totalDegree ≤ 2 := by
  unfold linearizationScaleSubstitution
  calc
    (MvPolynomial.X (R := F) (0 : Fin (d + 1)) *
        MvPolynomial.X (R := F) i.succ).totalDegree ≤
        (MvPolynomial.X (R := F) (0 : Fin (d + 1))).totalDegree +
          (MvPolynomial.X (R := F) i.succ).totalDegree :=
      MvPolynomial.totalDegree_mul
        (MvPolynomial.X (R := F) (0 : Fin (d + 1)))
        (MvPolynomial.X (R := F) i.succ)
    _ = 2 := by simp

theorem linearizationScaleExponent_injective {d : ℕ} :
    Function.Injective (@linearizationScaleExponent d) := by
  intro m n h
  apply Finsupp.ext
  intro i
  have hi := congrArg (fun z => z i.succ) h
  simpa [linearizationScaleExponent] using hi

omit [Fintype F] [DecidableEq F] in
theorem linearizationScaleSubstitution_monomial {d : ℕ} (m : Fin d →₀ ℕ) (c : F) :
    MvPolynomial.aeval
        (fun i : Fin d => linearizationScaleSubstitution (F := F) i)
        (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (linearizationScaleExponent m) c := by
  have hdegree : ∑ i : Fin d, m i = ∑ i ∈ m.support, m i := by
    have h := Finsupp.sum_of_support_subset m (Finset.subset_univ _)
      (fun (_ : Fin d) (e : ℕ) => e)
      (by
        intro i hi
        rfl)
    simpa [Finsupp.sum] using h.symm
  have hprod :
      (∏ a : Fin d,
          linearizationScaleSubstitution (F := F) a ^ m a) =
        MvPolynomial.X (R := F) (0 : Fin (d + 1)) ^ Finsupp.degree m *
          ∏ i : Fin d, MvPolynomial.X (R := F) i.succ ^ m i := by
    simp only [linearizationScaleSubstitution, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finsupp.degree_apply, hdegree]
  have hcons :
      (linearizationScaleExponent m).prod
          (fun n e => MvPolynomial.X (R := F) n ^ e) =
        MvPolynomial.X (R := F) (0 : Fin (d + 1)) ^ Finsupp.degree m *
          ∏ i : Fin d, MvPolynomial.X (R := F) i.succ ^ m i := by
    rw [Finsupp.prod_of_support_subset
      (linearizationScaleExponent m) (Finset.subset_univ _)]
    · simp [linearizationScaleExponent, Fin.prod_univ_succ]
    · intro i hi
      simp
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  simp only [MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_pow, hcons, hprod]

omit [Fintype F] [DecidableEq F] in
theorem linearizationScalePolynomial_monomial_expansion
    {d : ℕ} (p : MvPolynomial (Fin d) F) :
    linearizationScalePolynomial p =
      ∑ m ∈ p.support,
        MvPolynomial.monomial (linearizationScaleExponent m)
          ((p).coeff (m)) := by
  calc
    linearizationScalePolynomial p =
        MvPolynomial.aeval
          (fun i : Fin d => linearizationScaleSubstitution (F := F) i) p := by
            rfl
    _ = MvPolynomial.aeval
          (fun i : Fin d => linearizationScaleSubstitution (F := F) i)
          (∑ m ∈ p.support,
            MvPolynomial.monomial m ((p).coeff (m))) := by
              rw [MvPolynomial.support_sum_monomial_coeff]
    _ = ∑ m ∈ p.support,
        MvPolynomial.aeval
          (fun i : Fin d => linearizationScaleSubstitution (F := F) i)
          (MvPolynomial.monomial m ((p).coeff (m))) := by
            rw [map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      exact linearizationScaleSubstitution_monomial m _

omit [Fintype F] [DecidableEq F] in
theorem linearizationScalePolynomial_coeff {d : ℕ}
    (p : MvPolynomial (Fin d) F) (m : Fin d →₀ ℕ) :
    ((linearizationScalePolynomial p)).coeff ((linearizationScaleExponent m)) = (p).coeff (m) := by
  rw [linearizationScalePolynomial_monomial_expansion,
    MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · have hsum :
        (∑ n ∈ p.support,
          ((MvPolynomial.monomial (linearizationScaleExponent n)
              ((p).coeff (n)))).coeff ((linearizationScaleExponent m))) =
          ((MvPolynomial.monomial (linearizationScaleExponent m)
              ((p).coeff (m)))).coeff ((linearizationScaleExponent m)) :=
      Finset.sum_eq_single m
        (by
          intro n hn hnm
          have hne : linearizationScaleExponent n ≠
              linearizationScaleExponent m := by
            intro h
            exact hnm (linearizationScaleExponent_injective h)
          simp [hne, hne.symm])
        (by
          intro hnot
          exact (hnot hm).elim)
    rw [hsum]
    simp
  · have hsum :
        (∑ n ∈ p.support,
          ((MvPolynomial.monomial (linearizationScaleExponent n)
              ((p).coeff (n)))).coeff ((linearizationScaleExponent m))) = 0 :=
      Finset.sum_eq_zero (by
        intro n hn
        have hne : linearizationScaleExponent n ≠
            linearizationScaleExponent m := by
          intro h
          have hnm : n = m := linearizationScaleExponent_injective h
          exact hm (hnm ▸ hn)
        simp [hne, hne.symm])
    rw [hsum]
    exact (MvPolynomial.notMem_support_iff.mp hm).symm

theorem linearizationConsOne_sum {d : ℕ} (m : Fin d →₀ ℕ) :
    (Finsupp.cons 1 m).sum (fun _ e => e) = 1 + Finsupp.degree m := by
  rw [Finsupp.sum_cons']
  · change 1 + m.sum (fun _ e => e) = 1 + Finsupp.degree m
    rw [Finsupp.degree_apply]
    rfl
  · intro x
    rfl

omit [Fintype F] [DecidableEq F] in
theorem linearizationScalarPolynomial_coeff {d : ℕ}
    (p : MvPolynomial (Fin d) F) (m : Fin d →₀ ℕ) :
    ((linearizationScalarPolynomial p)).coeff ((linearizationScaleExponent m)) =
      if Finsupp.degree m = 1 then (p).coeff (m) else 0 := by
  rw [linearizationScalarPolynomial, MvPolynomial.coeff_sum]
  by_cases hdeg : Finsupp.degree m = 1
  · have hsum :
        (∑ n ∈ p.support,
          ((MvPolynomial.monomial (Finsupp.cons 1 n)
              ((p).coeff (n)))).coeff ((linearizationScaleExponent m))) =
          ((MvPolynomial.monomial (Finsupp.cons 1 m)
              ((p).coeff (m)))).coeff ((linearizationScaleExponent m)) :=
      Finset.sum_eq_single m
        (by
          intro n hn hnm
          have hne : Finsupp.cons 1 n ≠
              Finsupp.cons (Finsupp.degree m) m := by
            intro hEq
            apply hnm
            apply Finsupp.ext
            intro i
            have hi := congrArg (fun z => z i.succ) hEq
            simpa using hi
          simp [linearizationScaleExponent, hne, hne.symm])
        (by
          intro hnot
          have hcoeff : (p).coeff (m) = 0 :=
            MvPolynomial.notMem_support_iff.mp hnot
          simp [linearizationScaleExponent, hdeg, hcoeff])
    rw [hsum]
    simp [linearizationScaleExponent, hdeg]
  · have hsum :
        (∑ n ∈ p.support,
          ((MvPolynomial.monomial (Finsupp.cons 1 n)
              ((p).coeff (n)))).coeff ((linearizationScaleExponent m))) = 0 :=
      Finset.sum_eq_zero (by
        intro n hn
        have hne : Finsupp.cons 1 n ≠
            Finsupp.cons (Finsupp.degree m) m := by
          intro hEq
          have h0 := congrArg (fun z => z 0) hEq
          simp only [Finsupp.cons_zero] at h0
          exact hdeg h0.symm
        simp [linearizationScaleExponent, hne, hne.symm])
    rw [hsum]
    simp [hdeg]

omit [Fintype F] [DecidableEq F] in
theorem linearizationScale_eq_scalar_implies_homogeneous {d : ℕ}
    (p : MvPolynomial (Fin d) F)
    (hEq : linearizationScalePolynomial p = linearizationScalarPolynomial p) :
    p.IsHomogeneous 1 := by
  rw [MvPolynomial.IsHomogeneous]
  intro m hm
  by_contra hdeg
  have hone : (1 : Fin d → ℕ) = (fun _ : Fin d => 1) := by
    funext i
    rfl
  have hdeg0 : (Finsupp.weight (fun _ : Fin d => 1) m) ≠ 1 := by
    rw [← hone]
    exact hdeg
  have hdeg' : Finsupp.degree m ≠ 1 := by
    intro h
    apply hdeg0
    rw [← Finsupp.degree_eq_weight_one]
    exact h
  apply hm
  have hcoeff : (p).coeff (m) =
      if Finsupp.degree m = 1 then (p).coeff (m) else 0 := by
    calc
      (p).coeff (m) =
          ((linearizationScalePolynomial p)).coeff ((linearizationScaleExponent m)) := by
              symm
              exact linearizationScalePolynomial_coeff p m
      _ = ((linearizationScalarPolynomial p)).coeff ((linearizationScaleExponent m)) := by rw [hEq]
      _ = _ := linearizationScalarPolynomial_coeff p m
  simpa [hdeg'] using hcoeff

/-! ### The comparison polynomials as LDFs, and the verifier event -/

omit [Fintype F] [DecidableEq F] in
theorem linearizationScalarPolynomial_totalDegree_le {d r : ℕ}
    (p : MvPolynomial (Fin d) F) (hp : p.totalDegree ≤ r) :
    (linearizationScalarPolynomial p).totalDegree ≤ r + 1 := by
  unfold linearizationScalarPolynomial
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro m hm
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum :
      (Finsupp.cons 1 m).sum (fun x => id) = 1 + Finsupp.degree m := by
    change (Finsupp.cons 1 m).sum (fun _ e => e) = 1 + Finsupp.degree m
    exact linearizationConsOne_sum m
  rw [hsum]
  calc
    1 + Finsupp.degree m ≤ 1 + p.totalDegree :=
      Nat.add_le_add_left (MvPolynomial.le_totalDegree hm) 1
    _ ≤ 1 + r := Nat.add_le_add_left hp 1
    _ = r + 1 := Nat.add_comm 1 r

/-- The LDF `(t, y) ↦ g(t y)` of degree at most `2r`. -/
noncomputable def linearizationScaleLDF {d r : ℕ} (g : LDF F d r) :
    LDF F (d + 1) (2 * r) :=
  (g.comp (fun i : Fin d => linearizationScaleSubstitution (F := F) i)
    (fun i => linearizationScaleSubstitution_totalDegree_le i)).ofLE (by
      simp [Nat.mul_comm])

/-- The LDF `(t, y) ↦ t g(y)` of degree at most `r + 1`. -/
noncomputable def linearizationScalarLDF {d r : ℕ} (g : LDF F d r) :
    LDF F (d + 1) (r + 1) where
  poly := linearizationScalarPolynomial g.poly
  total_degree_le := linearizationScalarPolynomial_totalDegree_le g.poly g.total_degree_le

omit [Fintype F] [DecidableEq F] in
theorem linearizationScaleLDF_eval {d r : ℕ} (g : LDF F d r)
    (t : F) (y : Fin d → F) :
    (linearizationScaleLDF g).eval (Fin.cons t y) =
      g.eval (fun i => t * y i) := by
  unfold linearizationScaleLDF
  rw [LDF.ofLE_eval]
  rw [LDF.comp_eval]
  congr 1
  funext i
  simp [linearizationScaleSubstitution]

omit [Fintype F] [DecidableEq F] in
theorem linearizationScalarPolynomial_eval {d : ℕ}
    (p : MvPolynomial (Fin d) F) (z : Fin (d + 1) → F) :
    MvPolynomial.eval z (linearizationScalarPolynomial p) =
      z 0 * MvPolynomial.eval (fun i : Fin d => z i.succ) p := by
  calc
    MvPolynomial.eval z (linearizationScalarPolynomial p) =
        MvPolynomial.eval z
          (∑ m ∈ p.support,
            MvPolynomial.monomial (Finsupp.cons 1 m)
              ((p).coeff (m))) := by rfl
    _ = ∑ m ∈ p.support,
        MvPolynomial.eval z
          (MvPolynomial.monomial (Finsupp.cons 1 m)
            ((p).coeff (m))) := by
            rw [MvPolynomial.eval_sum]
    _ = z 0 * MvPolynomial.eval (fun i : Fin d => z i.succ) p := by
      rw [MvPolynomial.eval_eq' (fun i : Fin d => z i.succ) p]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [MvPolynomial.eval_monomial]
      rw [Finsupp.prod_of_support_subset
        (Finsupp.cons 1 m) (Finset.subset_univ _)]
      · simp [Fin.prod_univ_succ, mul_assoc, mul_comm]
      · intro i hi
        simp

omit [Fintype F] [DecidableEq F] in
theorem linearizationScalarLDF_eval {d r : ℕ} (g : LDF F d r)
    (t : F) (y : Fin d → F) :
    (linearizationScalarLDF g).eval (Fin.cons t y) = t * g.eval y := by
  change MvPolynomial.eval (Fin.cons t y)
      (linearizationScalarPolynomial g.poly) =
    t * MvPolynomial.eval y g.poly
  exact linearizationScalarPolynomial_eval (F := F) g.poly (Fin.cons t y)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem linearizationPoint_reconstruct {d : ℕ} (z : Fin (d + 1) → F) :
    Fin.cons (z 0) (fun i : Fin d => z i.succ) = z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The equation indexed by a point `(t,y)` in the linearization verifier. -/
def linearizationVerifierEvent {d r : ℕ} (g : LDF F d r)
    (z : Fin (d + 1) → F) : Prop :=
  g.eval (fun i => z 0 * z i.succ) = z 0 * g.eval (fun i => z i.succ)

omit [Fintype F] [DecidableEq F] in
theorem linearizationVerifierEvent_eq_commonLDF_event {d r R : ℕ}
    (g : LDF F d r) (hscale : 2 * r ≤ R) (hscalar : r + 1 ≤ R) :
    (fun z : Fin (d + 1) → F => linearizationVerifierEvent g z) =
      (fun z : Fin (d + 1) → F =>
        (LDF.ofLE hscale (linearizationScaleLDF g)).eval z =
          (LDF.ofLE hscalar (linearizationScalarLDF g)).eval z) := by
  funext z
  apply propext
  have hz := linearizationPoint_reconstruct z
  have hscale_eval :
      (LDF.ofLE hscale (linearizationScaleLDF g)).eval z =
        g.eval (fun i => z 0 * z i.succ) := by
    rw [LDF.ofLE_eval]
    rw [← hz]
    exact linearizationScaleLDF_eval g (z 0) (fun i => z i.succ)
  have hscalar_eval :
      (LDF.ofLE hscalar (linearizationScalarLDF g)).eval z =
        z 0 * g.eval (fun i => z i.succ) := by
    rw [LDF.ofLE_eval]
    rw [← hz]
    exact linearizationScalarLDF_eval g (z 0) (fun i => z i.succ)
  rw [hscale_eval, hscalar_eval]
  rfl

/-! ### Claim 5.21 -/

/-- **Claim 5.21 of DFKRS.** For an LDF `g` of degree at most `r` and a common degree bound `R`
with `2r ≤ R`, `r + 1 ≤ R` and `R / |F| < |F|^{-1/2}`: either `g` is homogeneous of degree one,
or `g(t y) = t g(y)` holds for less than a `|F|^{-1/2}` fraction of the points `(t, y)`. The
degree bound `R` is a parameter supplied by the caller. -/
theorem linearizationVerifierAlternative {d r R : ℕ} (g : LDF F d r)
    (hscale : 2 * r ≤ R) (hscalar : r + 1 ≤ R)
    (herror : (R : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2)) :
    g.poly.IsHomogeneous 1 ∨
      Probability.eventProb (fun z : Fin (d + 1) → F =>
        (LDF.ofLE hscale (linearizationScaleLDF g)).eval z =
          (LDF.ofLE hscalar (linearizationScalarLDF g)).eval z) <
        (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) := by
  by_cases heq :
      (LDF.ofLE hscale (linearizationScaleLDF g)).poly =
        (LDF.ofLE hscalar (linearizationScalarLDF g)).poly
  · left
    apply linearizationScale_eq_scalar_implies_homogeneous
    change linearizationScalePolynomial g.poly =
      linearizationScalarPolynomial g.poly at heq
    exact heq
  · right
    have hdis := LDF.disagree_fraction heq
    calc
      Probability.eventProb (fun z : Fin (d + 1) → F =>
          (LDF.ofLE hscale (linearizationScaleLDF g)).eval z =
            (LDF.ofLE hscalar (linearizationScalarLDF g)).eval z) ≤
          (R : ℝ) / (Fintype.card F : ℝ) := hdis
      _ < (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) := herror

end
end
end PCP.DFKRS
