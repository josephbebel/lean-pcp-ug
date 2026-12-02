import PCP.MRLowDegree.Degree.LinearSubstitution
import PCP.BGHSV04.Structured.ZeroPropagation
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Polynomial form of zero propagation

Equation (4) of the paper transforms the current constraint polynomial into the next one. This
file defines that operation on multivariate polynomials (`zeroPropagationPolynomialNext`) and its
iterates (`zeroPropagationPolynomialFamily`), and proves the two properties the low-degree test
needs: evaluation agrees with the function-level operation `zeroPropagationNext`, and each step
raises the total degree by at most `h - 1`, where `h` is the number of nodes.
-/

namespace PCP.BGHSV04
section

noncomputable section

open scoped BigOperators

/-- Equation (4) at coordinate `j`, on polynomials: `∑_k p(x with x_j := nodes k) · x_j^k`. -/
def zeroPropagationPolynomialNext
    {F : Type*} [Field F] {m h : ℕ}
    (nodes : Fin h → F) (j : Fin m)
    (p : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  ∑ k : Fin h,
    MvPolynomial.aeval
      (fun q => if q = j then MvPolynomial.C (nodes k) else MvPolynomial.X q) p *
      MvPolynomial.X j ^ (k : ℕ)

/-- The iterates of Equation (4) on polynomials: stage `0` is `p₀`, and stage `s + 1` applies
`zeroPropagationPolynomialNext` at coordinate `s` to stage `s` (for `s < m`; past the last
coordinate the definition returns `p₀`). -/
def zeroPropagationPolynomialFamily
    {F : Type*} [Field F] {m h : ℕ}
    (nodes : Fin h → F) (p₀ : MvPolynomial (Fin m) F) :
    ℕ → MvPolynomial (Fin m) F
  | 0 => p₀
  | s + 1 =>
      if hs : s < m then
        zeroPropagationPolynomialNext nodes ⟨s, hs⟩
          (zeroPropagationPolynomialFamily nodes p₀ s)
      else p₀

theorem eval_zeroPropagationPolynomialNext
    {F : Type*} [Field F] {m h : ℕ}
    (nodes : Fin h → F) (j : Fin m)
    (p : MvPolynomial (Fin m) F) (x : Fin m → F) :
    MvPolynomial.eval x (zeroPropagationPolynomialNext nodes j p) =
      zeroPropagationNext nodes j (fun y => MvPolynomial.eval y p) x := by
  classical
  unfold zeroPropagationPolynomialNext zeroPropagationNext
  rw [MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow]
  have hsub :
      MvPolynomial.eval x
          (MvPolynomial.aeval
            (fun q => if q = j then MvPolynomial.C (nodes k) else MvPolynomial.X q) p) =
        MvPolynomial.eval (Function.update x j (nodes k)) p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
    have hcoeff :
        (MvPolynomial.eval x).comp (algebraMap F (MvPolynomial (Fin m) F)) =
          RingHom.id F := by
      ext a
      simp
    rw [hcoeff, MvPolynomial.eval₂_id]
    have hval :
        (fun s => MvPolynomial.eval x
          (if s = j then MvPolynomial.C (nodes k) else MvPolynomial.X s)) =
          Function.update x j (nodes k) := by
      funext q
      by_cases hq : q = j
      · subst q
        simp [Function.update_self]
      · simp [hq]
    rw [hval]
  rw [hsub]
  simp

theorem eval_aeval_eq_aeval_eval
    {F : Type*} [Field F] {σ τ : Type*}
    (φ : σ → MvPolynomial τ F) (p : MvPolynomial σ F) (x : τ → F) :
    MvPolynomial.eval x (MvPolynomial.aeval φ p) =
      MvPolynomial.aeval (fun i => MvPolynomial.eval x (φ i)) p := by
  change MvPolynomial.aeval x (MvPolynomial.aeval φ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  simp only [MvPolynomial.aeval_eq_eval]

theorem eval_zeroPropagationPolynomialFamily
    {F : Type*} [Field F] {m h : ℕ}
    (nodes : Fin h → F) (p₀ : MvPolynomial (Fin m) F)
    (j : ℕ) (x : Fin m → F) :
    MvPolynomial.eval x (zeroPropagationPolynomialFamily nodes p₀ j) =
      zeroPropagationFamily nodes (fun y => MvPolynomial.eval y p₀) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ s ih =>
      by_cases hs : s < m
      · simp only [zeroPropagationPolynomialFamily, dite_eq_left hs, zeroPropagationFamily]
        rw [eval_zeroPropagationPolynomialNext]
        have hfun :
            (fun y => MvPolynomial.eval y
              (zeroPropagationPolynomialFamily nodes p₀ s)) =
              zeroPropagationFamily nodes (fun y => MvPolynomial.eval y p₀) s := by
          funext y
          exact ih y
        rw [hfun]
      · simp only [zeroPropagationPolynomialFamily, dite_eq_right hs, zeroPropagationFamily]

theorem totalDegree_zeroPropagationPolynomialNext_le
    {F : Type*} [Field F] {m h : ℕ}
    (nodes : Fin h → F) (j : Fin m)
    (p : MvPolynomial (Fin m) F) :
    (zeroPropagationPolynomialNext nodes j p).totalDegree ≤
      p.totalDegree + (h - 1) := by
  classical
  unfold zeroPropagationPolynomialNext
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  have hsub :
      (MvPolynomial.aeval
        (fun q => if q = j then MvPolynomial.C (nodes k) else MvPolynomial.X q) p).totalDegree ≤
        p.totalDegree := by
    apply PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one
    intro q
    by_cases hq : q = j
    · subst q
      simp
    · simp [hq]
  have hpow :
      (MvPolynomial.X j ^ (k : ℕ) : MvPolynomial (Fin m) F).totalDegree ≤ (k : ℕ) := by
    simp
  calc
    (MvPolynomial.aeval
        (fun q => if q = j then MvPolynomial.C (nodes k) else MvPolynomial.X q) p *
        MvPolynomial.X j ^ (k : ℕ)).totalDegree ≤
        (MvPolynomial.aeval
          (fun q => if q = j then MvPolynomial.C (nodes k) else MvPolynomial.X q) p).totalDegree +
          (MvPolynomial.X j ^ (k : ℕ)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ p.totalDegree + (k : ℕ) := Nat.add_le_add hsub hpow
    _ ≤ p.totalDegree + (h - 1) := by omega

/-- Stage `j` of polynomial zero propagation has total degree at most `deg p₀ + j (h - 1)`. -/
theorem totalDegree_zeroPropagationPolynomialFamily_le
    {F : Type*} [Field F] {m h : ℕ}
    (nodes : Fin h → F) (p₀ : MvPolynomial (Fin m) F) (j : ℕ) :
    (zeroPropagationPolynomialFamily nodes p₀ j).totalDegree ≤
      p₀.totalDegree + j * (h - 1) := by
  induction j with
  | zero => simp [zeroPropagationPolynomialFamily]
  | succ s ih =>
      by_cases hs : s < m
      · simp only [zeroPropagationPolynomialFamily, dite_eq_left hs]
        calc
          (zeroPropagationPolynomialNext nodes ⟨s, hs⟩
            (zeroPropagationPolynomialFamily nodes p₀ s)).totalDegree ≤
              (zeroPropagationPolynomialFamily nodes p₀ s).totalDegree + (h - 1) :=
            totalDegree_zeroPropagationPolynomialNext_le nodes ⟨s, hs⟩ _
          _ ≤ (p₀.totalDegree + s * (h - 1)) + (h - 1) :=
            Nat.add_le_add_right ih _
          _ = p₀.totalDegree + (s + 1) * (h - 1) := by
            rw [Nat.succ_mul]
            omega
      · simp only [zeroPropagationPolynomialFamily, dite_eq_right hs]
        omega

theorem totalDegree_polynomial_toMvPolynomial_le_natDegree
    {F : Type*} [Field F] {m : ℕ}
    (i : Fin m) (p : Polynomial F) :
    (Polynomial.toMvPolynomial i p).totalDegree ≤ p.natDegree := by
  change (Polynomial.aeval (MvPolynomial.X i) p : MvPolynomial (Fin m) F).totalDegree ≤
    p.natDegree
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le ?_
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  rw [MvPolynomial.totalDegree_X]
  simpa using hk

theorem totalDegree_le_sum_degreeOf
    {F σ : Type*} [CommSemiring F] [Fintype σ]
    (p : MvPolynomial σ F) :
    p.totalDegree ≤ ∑ i : σ, p.degreeOf i := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro d hd
  calc
    d.sum (fun _ e => e) = ∑ i : σ, d i := by simp [Finsupp.sum_fintype]
    _ ≤ ∑ i : σ, p.degreeOf i := by
      exact Finset.sum_le_sum fun i hi => MvPolynomial.monomial_le_degreeOf i hd

end

end
end PCP.BGHSV04
