import Grassmann.Affine.Cocycle.BLR

/-!
# Degree-`≤ d` finite-difference functions as a code

The functions `V → K` of finite-difference degree `≤ d` are closed under addition, negation and
translation. Given a positive lower bound on the relative distance between two distinct such
functions (the structure `DegreeLECodeDistance`), they form a `FunctionCode`, so the cocycle
exactification of `Grassmann.Affine.Cocycle.BLR` applies. The resulting
`approxCocycleSoundness` gives the completion theorem
`DegreeLECodeDistance.exists_degreeLE_succ_close_of_derivativeApprox`: candidate derivatives of
degree `≤ d` that agree with the derivatives of `f` except on an `ε` fraction of pairs `(h, x)`
make `f` close to a function of degree `≤ d + 1`.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace FiniteDifference

variable {V K : Type*} {d : ℕ}

/-- Alternating cube sums are additive in the sampled function. -/
theorem alternatingCubeSum_add
    [AddCommMonoid V] [Ring K]
    (f g : V → K) (x : V) (dirs : Fin d → V) :
    alternatingCubeSum (fun y : V => f y + g y) x dirs =
      alternatingCubeSum f x dirs + alternatingCubeSum g x dirs := by
  classical
  unfold alternatingCubeSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro bits _hbits
  rw [mul_add]

/-- Alternating cube sums commute with pointwise negation. -/
theorem alternatingCubeSum_neg
    [AddCommMonoid V] [Ring K]
    (f : V → K) (x : V) (dirs : Fin d → V) :
    alternatingCubeSum (fun y : V => -f y) x dirs =
      -alternatingCubeSum f x dirs := by
  classical
  unfold alternatingCubeSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro bits _hbits
  rw [mul_neg]

/-- Alternating cube sums of the zero function vanish. -/
theorem alternatingCubeSum_zero
    [AddCommMonoid V] [Ring K] (x : V) (dirs : Fin d → V) :
    alternatingCubeSum (fun _y : V => (0 : K)) x dirs = 0 := by
  classical
  simp [alternatingCubeSum]

/-- The alternating sum of `y ↦ f (y + h)` at base `x` is the alternating sum of `f` at `x + h`. -/
theorem alternatingCubeSum_translate
    [AddCommGroup V] [Ring K]
    (f : V → K) (h x : V) (dirs : Fin d → V) :
    alternatingCubeSum (fun y : V => f (y + h)) x dirs =
      alternatingCubeSum f (x + h) dirs := by
  classical
  unfold alternatingCubeSum
  apply Finset.sum_congr rfl
  intro bits _hbits
  rw [cubePoint_add_base]

/-- Degree-`≤ d` functions are closed under addition. -/
theorem degreeLE_add
    [AddCommMonoid V] [Ring K]
    {f g : V → K} (hf : DegreeLE d f) (hg : DegreeLE d g) :
    DegreeLE d (fun x : V => f x + g x) := by
  intro x dirs
  rw [alternatingCubeSum_add, hf x dirs, hg x dirs]
  simp

/-- Degree-`≤ d` functions are closed under negation. -/
theorem degreeLE_neg
    [AddCommMonoid V] [Ring K]
    {f : V → K} (hf : DegreeLE d f) :
    DegreeLE d (fun x : V => -f x) := by
  intro x dirs
  rw [alternatingCubeSum_neg, hf x dirs]
  simp

/-- The zero function has every finite-difference degree. -/
theorem degreeLE_zero
    [AddCommMonoid V] [Ring K] :
    DegreeLE d (fun _x : V => (0 : K)) := by
  intro x dirs
  exact alternatingCubeSum_zero x dirs

/-- Degree-`≤ d` functions are closed under translations of the input. -/
theorem degreeLE_translate
    [AddCommGroup V] [Ring K]
    {f : V → K} (hf : DegreeLE d f) (h : V) :
    DegreeLE d (fun x : V => f (x + h)) := by
  intro x dirs
  rw [alternatingCubeSum_translate]
  exact hf (x + h) dirs

/--
A positive lower bound `distanceLower` on the relative distance of the degree-`≤ d` code: two
distinct functions of finite-difference degree `≤ d` differ on at least a `distanceLower` fraction
of `V`. For `V = Kⁿ` it is constructed in `DegreeLEPolynomialBridge.degreeLECodeDistance` from a
polynomial representation and Schwartz–Zippel.
-/
structure DegreeLECodeDistance
    (V K : Type*) [Fintype V] [AddCommGroup V] [Ring K] (d : ℕ) where
  distanceLower : ℝ
  distanceLower_pos : 0 < distanceLower
  distance :
    ∀ ⦃p q : V → K⦄,
      DegreeLE d p → DegreeLE d q → p ≠ q →
        distanceLower ≤ Probability.eventProb (fun x : V => p x ≠ q x)

namespace DegreeLECodeDistance

variable [Fintype V] [AddCommGroup V] [Ring K]

/--
The error function of the exactification: `3 (ζ / δ)` when `6 (ζ / δ) < 1`, where
`δ = D.distanceLower`, and the trivial bound `1` otherwise.
-/
def cocycleErrorBound (D : DegreeLECodeDistance V K d) (ζ : ℝ) : ℝ :=
  if 6 * (ζ / D.distanceLower) < 1 then 3 * (ζ / D.distanceLower) else 1

/-- The degree-`≤ d` functions as a `FunctionCode` with relative distance `D.distanceLower`. -/
def functionCode (D : DegreeLECodeDistance V K d) : FunctionCode V K where
  Code := fun f => DegreeLE d f
  distanceLower := D.distanceLower
  distanceLower_pos := D.distanceLower_pos
  add_mem := by
    intro p q hp hq
    exact degreeLE_add hp hq
  translate_mem := by
    intro p hp h
    exact degreeLE_translate hp h
  distance := by
    intro p q hp hq hpq
    exact D.distance hp hq hpq

instance (D : DegreeLECodeDistance V K d) :
    (functionCode D).AdditiveGroupClosure where
  zero_mem := by
    simp [functionCode, degreeLE_zero]
  neg_mem := by
    intro p hp
    exact degreeLE_neg hp

/--
Cocycle exactification for the degree-`≤ d` code: if every `Q h` has degree `≤ d`, the pointwise
cocycle law fails with probability at most `ζ`, and `6 (ζ / δ) < 1` with `δ = D.distanceLower`,
then there is an exact cocycle `Q'` with every `Q' h` of degree `≤ d` and `Q h x ≠ Q' h x` for at
most a `3 (ζ / δ)` fraction of pairs `(h, x)`.
-/
theorem exists_exactCocycle_close
    [Nonempty V] [Fintype K] [DecidableEq K]
    (D : DegreeLECodeDistance V K d)
    {Q : V → V → K} (hQ : ∀ h : V, DegreeLE d (Q h)) {ζ : ℝ}
    (hpoint : Probability.eventProb (derivativeCocycleSampleFailure Q) ≤ ζ)
    (hsmall : 6 * (ζ / D.distanceLower) < 1) :
    ∃ Q' : V → V → K,
      DerivativeCocycleExact Q' ∧
        (∀ h : V, DegreeLE d (Q' h)) ∧
          Probability.eventProb (derivativeCandidateDisagreement Q Q') ≤
            3 * (ζ / D.distanceLower) := by
  let C := functionCode D
  have hQcode : ∀ h : V, C.Code (Q h) := by
    simpa [C, functionCode] using hQ
  have hsmallC : 6 * (ζ / C.distanceLower) < 1 := by
    simpa [C, functionCode] using hsmall
  let : DecidablePred C.Code := fun f => Classical.propDecidable (C.Code f)
  have : Fintype (FunctionCode.SemidirectElement C) := by
    classical
    infer_instance
  have : DecidableEq (FunctionCode.SemidirectElement C) := by
    classical
    infer_instance
  rcases FunctionCode.exists_exactFunctionalCocycle_close_of_pointCocycleFailure_le
      (C := C) hQcode hpoint hsmallC with
    ⟨Q', hQ'code, hexact_fun, _hclose_code, hclose_point⟩
  refine ⟨Q', ?_, hQ'code, ?_⟩
  · intro h k x
    exact congrFun (hexact_fun h k) x
  · exact hclose_point

/--
The `ApproxCocycleSoundness` for degree-`≤ d` fibers with error function `cocycleErrorBound D`.
Outside the regime `6 (ζ / δ) < 1` the zero family serves as the exact cocycle.
-/
def approxCocycleSoundness
    [Nonempty V] [Fintype K] [DecidableEq K]
    (D : DegreeLECodeDistance V K d) :
    ApproxCocycleSoundness V K d where
  errorBound := cocycleErrorBound D
  exactify := by
    intro Q ζ hQ hpoint
    by_cases hsmall : 6 * (ζ / D.distanceLower) < 1
    · rcases exists_exactCocycle_close D hQ hpoint hsmall with
        ⟨Q', hexact, hQ', hclose⟩
      refine ⟨Q', hexact, hQ', ?_⟩
      simpa [cocycleErrorBound, hsmall] using hclose
    · refine ⟨fun _h _x => 0, ?_, ?_, ?_⟩
      · intro h k x
        simp
      · intro h
        exact degreeLE_zero
      · simpa [cocycleErrorBound, hsmall] using
          (Probability.eventProb_le_one (derivativeCandidateDisagreement Q (fun _h _x => 0)))

/--
Completion from a code-distance bound: if every `Q h` has degree `≤ d` and `Q` differs from the
derivatives of `f` with probability at most `ε`, then `f` is `(ε + cocycleErrorBound D (3ε))`-close
to a function of degree `≤ d + 1`.
-/
theorem exists_degreeLE_succ_close_of_derivativeApprox
    [Nonempty V] [Fintype K] [Nonempty K] [DecidableEq K]
    (D : DegreeLECodeDistance V K d)
    (f : V → K) {Q : V → V → K} {ε : ℝ}
    (hdeg : ∀ h : V, DegreeLE d (Q h))
    (happrox : Probability.eventProb (derivativeApproxSampleError f Q) ≤ ε) :
    ∃ g : V → K,
      DegreeLE (d + 1) g ∧
        Probability.eventProb (fun x : V => f x ≠ g x) ≤
          ε + cocycleErrorBound D (3 * ε) := by
  exact exists_degreeLE_succ_close_of_approxDerivativeFamily
    (approxCocycleSoundness D) f hdeg happrox

/--
Completion from a code-distance bound with a separate cocycle-failure bound: if moreover the
cocycle law for `Q` fails with probability at most `ζ`, then `f` is
`(ε + cocycleErrorBound D ζ)`-close to a function of degree `≤ d + 1`.
-/
theorem exists_degreeLE_succ_close_of_approxCocycle_derivativeApprox
    [Nonempty V] [Fintype K] [Nonempty K] [DecidableEq K]
    (D : DegreeLECodeDistance V K d)
    (f : V → K) {Q : V → V → K} {ε ζ : ℝ}
    (hdeg : ∀ h : V, DegreeLE d (Q h))
    (hfail : Probability.eventProb (derivativeCocycleSampleFailure Q) ≤ ζ)
    (happrox : Probability.eventProb (derivativeApproxSampleError f Q) ≤ ε) :
    ∃ g : V → K,
      DegreeLE (d + 1) g ∧
        Probability.eventProb (fun x : V => f x ≠ g x) ≤
          ε + cocycleErrorBound D ζ := by
  exact Grassmann.Affine.FiniteDifference.exists_degreeLE_succ_close_of_approxCocycle_derivativeApprox
    (approxCocycleSoundness D) f hdeg hfail happrox

end DegreeLECodeDistance

end FiniteDifference

end

end Grassmann.Affine
