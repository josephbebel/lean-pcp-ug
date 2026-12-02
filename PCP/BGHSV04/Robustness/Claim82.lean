import PCP.Composition.PaperSoundness
import PCP.Polynomial.SchwartzZippel
import PCP.RobustLTC.Basic

/-!
# §8.1 identity-test robustness

This file formalizes the polynomial part of Claim 8.2 of the paper. The identity test reads one
value and accepts exactly when it is zero. If the table is close to a nonzero low-degree
polynomial, then by the Schwartz–Zippel bound it vanishes only on a small set, apart from the
points where it differs from the polynomial, so the expected local distance of the test is large.

The theorem concerns the finite-field identity test alone, not the full verifier of §6.
-/

namespace PCP.BGHSV04
section



noncomputable section

set_option linter.style.haveILetI false

/-- The one-symbol local distance of `f x` from the identity-test accepting answer `0`. -/
def identityTestDistance {F Ω : Type*} [Zero F] [DecidableEq F]
    (f : Ω → F) (x : Ω) : ℝ :=
  if f x = 0 then 0 else 1

/-- The distance of a table `w` to the zero table is the average of the identity-test distance
over all points. -/
theorem distanceToZeroCode_eq_avg_identityTestDistance
    {F Ω : Type*} [Zero F] [Fintype F] [Fintype Ω]
    [DecidableEq F] [DecidableEq Ω] (w : Ω → F) :
    PCP.RobustLTC.distanceToCode ({fun _ => 0} : Set (Ω → F)) w =
      Probability.avg (fun x => identityTestDistance w x) := by
  classical
  have hc :
      (Finset.univ : Finset (Ω → F)).filter
          (fun c => c = (fun _ => 0)) =
        {fun _ => 0} := by
    ext c
    simp
  have hcard :
      ((Finset.univ : Finset Ω).filter (fun x => w x ≠ 0)).card =
        ∑ x : Ω, if w x = 0 then 0 else 1 := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases heq : w x = 0
    · rw [ite_eq_right (by intro hne; exact hne heq), ite_eq_left heq]
    · rw [ite_eq_left heq, ite_eq_right heq]
  simp [PCP.RobustLTC.distanceToCode, hc, hcard,
    PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance,
    identityTestDistance, Probability.avg]

/-- If `f` differs from a nonzero polynomial `p` of total degree at most `d` with probability at
most `ε`, and `d / |F| ≤ η`, then the expected identity-test distance of `f` is at least
`1 - η - ε`. -/
theorem identityTest_expectedDistance_ge_of_polynomial
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (p : MvPolynomial (Fin m) F) (f : (Fin m → F) → F)
    {ε η : ℝ} (hp : p ≠ 0) (hdeg : p.totalDegree ≤ d)
    (hclose : Probability.eventProb (fun x : Fin m → F =>
      f x ≠ MvPolynomial.eval x p) ≤ ε)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ η) :
    1 - η - ε ≤ Probability.avg (fun x : Fin m → F => identityTestDistance f x) := by
  classical
  letI : Nonempty (Fin m → F) := inferInstance
  have hrootProb : Probability.eventProb (fun x : Fin m → F =>
      MvPolynomial.eval x p = 0) ≤ η := by
    exact (PCP.mvPolynomial_zero_eventProb_le_degree_div_card p hp hdeg).trans hroot
  have hzero_mono : ∀ x : Fin m → F,
      f x = 0 → MvPolynomial.eval x p = 0 ∨
        f x ≠ MvPolynomial.eval x p := by
    intro x hfx
    by_cases heval : MvPolynomial.eval x p = 0
    · exact Or.inl heval
    · right
      intro hfe
      apply heval
      rw [← hfe, hfx]
  have hzero : Probability.eventProb (fun x : Fin m → F => f x = 0) ≤ η + ε := by
    calc
      Probability.eventProb (fun x : Fin m → F => f x = 0) ≤
          Probability.eventProb (fun x : Fin m → F =>
            MvPolynomial.eval x p = 0 ∨ f x ≠ MvPolynomial.eval x p) :=
        Probability.eventProb_mono hzero_mono
      _ ≤ Probability.eventProb (fun x : Fin m → F => MvPolynomial.eval x p = 0) +
          Probability.eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x p) :=
        Probability.eventProb_or_le _ _
      _ ≤ η + ε := add_le_add hrootProb hclose
  have hcomplement := Probability.eventProb_not_eq_one_sub
    (fun x : Fin m → F => f x = 0)
  have hdist : Probability.avg (fun x : Fin m → F => identityTestDistance f x) =
      Probability.eventProb (fun x : Fin m → F => f x ≠ 0) := by
    unfold identityTestDistance Probability.eventProb
    congr 1
    funext x
    by_cases hfx : f x = 0 <;> simp [hfx]
  rw [hdist, hcomplement] at *
  linarith

/-- **Claim 8.2.** If the identity-test table `f` is `8ε`-close to a nonzero polynomial of total
degree at most `d` and `d / |F| ≤ ε`, then the expected identity-test distance is at least
`1 - 9ε`. -/
theorem identityTest_expectedDistance_ge_claim82
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (p : MvPolynomial (Fin m) F) (f : (Fin m → F) → F)
    {ε : ℝ} (hp : p ≠ 0) (hdeg : p.totalDegree ≤ d)
    (hclose : Probability.eventProb (fun x : Fin m → F =>
      f x ≠ MvPolynomial.eval x p) ≤ 8 * ε)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    1 - 9 * ε ≤ Probability.avg (fun x : Fin m → F => identityTestDistance f x) := by
  have h := identityTest_expectedDistance_ge_of_polynomial p f hp hdeg hclose hroot
  linarith

end

end
end PCP.BGHSV04
