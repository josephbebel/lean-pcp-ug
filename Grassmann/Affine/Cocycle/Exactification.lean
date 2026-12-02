import Grassmann.Affine.Cocycle.Completion

/-!
# Approximate cocycle exactification for the finite-difference induction

The induction step of the finite-difference Reed–Muller low-degree test replaces an approximate
additive derivative cocycle `Q` by a nearby exact cocycle `Q'`. The structure
`ApproxCocycleSoundness` records such an exactification theorem for degree-`≤ d` fibers, with an
error function `errorBound`. From it, this file proves that if candidate derivatives `Q h` of
degree `≤ d` agree with the derivatives of `f` except on an `ε` fraction of pairs `(h, x)`, then
`f` is `(ε + errorBound (3ε))`-close to a function of degree `≤ d + 1`
(`exists_degreeLE_succ_close_of_approxDerivativeFamily`). An instance of the structure is
`DegreeLECodeDistance.approxCocycleSoundness` in `Grassmann.Affine.FiniteDifference.DegreeCode`,
built from a positive distance bound for the degree-`≤ d` code.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/-- The two candidate derivative families differ at the sample `(h, x)`: `Q h x ≠ Q' h x`. -/
def derivativeCandidateDisagreement
    (Q Q' : V → V → K) (sample : DerivativeApproxSample V) : Prop :=
  Q sample.1 sample.2 ≠ Q' sample.1 sample.2

/--
If `Q` errs against the true derivative family with probability `a` and `Q'` differs from `Q`
with probability `b`, then `Q'` errs with probability at most `a + b`.
-/
theorem derivativeApproxSampleError_eventProb_le_add_candidateDisagreement
    [Fintype V] [Add V] [Sub K]
    (f : V → K) (Q Q' : V → V → K) :
    Probability.eventProb (derivativeApproxSampleError f Q') ≤
      Probability.eventProb (derivativeApproxSampleError f Q) +
        Probability.eventProb (derivativeCandidateDisagreement Q Q') := by
  classical
  have hsubset :
      ∀ sample : DerivativeApproxSample V,
        derivativeApproxSampleError f Q' sample →
          derivativeApproxSampleError f Q sample ∨
            derivativeCandidateDisagreement Q Q' sample := by
    intro sample hbad
    by_cases hQ : derivativeApproxSampleError f Q sample
    · exact Or.inl hQ
    · right
      intro hsame
      have hQeq :
          Q sample.1 sample.2 = additiveDerivative f sample.1 sample.2 := by
        by_contra hne
        exact hQ hne
      have hQ'eq :
          Q' sample.1 sample.2 = additiveDerivative f sample.1 sample.2 := by
        rw [← hsame]
        exact hQeq
      exact hbad hQ'eq
  calc
    Probability.eventProb (derivativeApproxSampleError f Q')
        ≤ Probability.eventProb
            (fun sample : DerivativeApproxSample V =>
              derivativeApproxSampleError f Q sample ∨
                derivativeCandidateDisagreement Q Q' sample) :=
          Probability.eventProb_mono hsubset
    _ ≤ Probability.eventProb (derivativeApproxSampleError f Q) +
        Probability.eventProb (derivativeCandidateDisagreement Q Q') :=
          Probability.eventProb_or_le
            (derivativeApproxSampleError f Q)
            (derivativeCandidateDisagreement Q Q')

/--
An approximate cocycle exactification theorem for degree-`≤ d` fibers, with error function
`errorBound`: every family `Q` with all `Q h` of degree `≤ d` whose pointwise cocycle law fails with
probability at most `ζ` over uniform triples `(h, k, x)` agrees, outside a set of pairs `(h, x)` of
density at most `errorBound ζ`, with an exact cocycle `Q'` whose fibers also have degree `≤ d`.
-/
structure ApproxCocycleSoundness
    (V K : Type*) [Fintype V] [AddCommGroup V] [Ring K] (d : ℕ) where
  errorBound : ℝ → ℝ
  exactify :
    ∀ (Q : V → V → K) (ζ : ℝ),
      (∀ h : V, DegreeLE d (Q h)) →
      Probability.eventProb (derivativeCocycleSampleFailure Q) ≤ ζ →
        ∃ Q' : V → V → K,
          DerivativeCocycleExact Q' ∧
            (∀ h : V, DegreeLE d (Q' h)) ∧
              Probability.eventProb (derivativeCandidateDisagreement Q Q') ≤ errorBound ζ

/--
Completion from approximate cocycle exactification. If every `Q h` has degree `≤ d`, the cocycle
law for `Q` fails with probability at most `ζ`, and `Q` differs from the derivatives of `f` with
probability at most `ε`, then `f` is `(ε + A.errorBound ζ)`-close to a function of degree
`≤ d + 1`.
-/
theorem exists_degreeLE_succ_close_of_approxCocycle_derivativeApprox
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (A : ApproxCocycleSoundness V K d)
    (f : V → K) {Q : V → V → K} {ε ζ : ℝ}
    (hdeg : ∀ h : V, DegreeLE d (Q h))
    (hfail : Probability.eventProb (derivativeCocycleSampleFailure Q) ≤ ζ)
    (happrox : Probability.eventProb (derivativeApproxSampleError f Q) ≤ ε) :
    ∃ g : V → K,
      DegreeLE (d + 1) g ∧
        Probability.eventProb (fun x : V => f x ≠ g x) ≤ ε + A.errorBound ζ := by
  rcases A.exactify Q ζ hdeg hfail with
    ⟨Q', hQ'exact, hQ'deg, hQ'close⟩
  have happrox' :
      Probability.eventProb (derivativeApproxSampleError f Q') ≤ ε + A.errorBound ζ := by
    calc
      Probability.eventProb (derivativeApproxSampleError f Q')
          ≤ Probability.eventProb (derivativeApproxSampleError f Q) +
              Probability.eventProb (derivativeCandidateDisagreement Q Q') :=
            derivativeApproxSampleError_eventProb_le_add_candidateDisagreement f Q Q'
      _ ≤ ε + A.errorBound ζ := by
            linarith
  exact exists_degreeLE_succ_close_of_exactCocycle_derivativeApprox
    f hQ'exact hQ'deg happrox'

/--
If every `Q h` has degree `≤ d` and `Q` differs from the derivatives of `f` with probability at
most `ε`, then `f` is `(ε + A.errorBound (3ε))`-close to a function of degree `≤ d + 1`. The cocycle
failure of `Q` is at most `3ε` by `derivativeCocycleFailure_eventProb_le_three_pair_error`.
-/
theorem exists_degreeLE_succ_close_of_approxDerivativeFamily
    [Fintype V] [Nonempty V] [AddCommGroup V]
    [Ring K] [Fintype K] [Nonempty K] [DecidableEq K]
    (A : ApproxCocycleSoundness V K d)
    (f : V → K) {Q : V → V → K} {ε : ℝ}
    (hdeg : ∀ h : V, DegreeLE d (Q h))
    (happrox : Probability.eventProb (derivativeApproxSampleError f Q) ≤ ε) :
    ∃ g : V → K,
      DegreeLE (d + 1) g ∧
        Probability.eventProb (fun x : V => f x ≠ g x) ≤ ε + A.errorBound (3 * ε) := by
  have hfail :
      Probability.eventProb (derivativeCocycleSampleFailure Q) ≤ 3 * ε := by
    have hraw := derivativeCocycleFailure_eventProb_le_three_pair_error f Q
    linarith
  exact exists_degreeLE_succ_close_of_approxCocycle_derivativeApprox
    A f hdeg hfail happrox

end FiniteDifference

end

end Grassmann.Affine
