import Grassmann.Affine.Cocycle.Exactification

/-!
# Code-distance form of cocycle failures

Let `C` be a `FunctionCode`: a family of functions `V → K` closed under addition and translation,
any two distinct members of which differ on at least a `C.distanceLower` fraction of `V`. If every
candidate derivative `Q h` lies in `C`, then whenever the cocycle law
`Q (h + k) = fun x => Q h (x + k) + Q k x` fails as an identity of functions, both sides are
codewords, so it fails at a `C.distanceLower` fraction of points `x`. Averaging, the probability
over pairs `(h, k)` that the functional law fails is at most the pointwise failure probability over
triples `(h, k, x)` divided by `C.distanceLower`
(`functionalCocycleFailure_eventProb_le_pointFailure_div_distance`).

The file also defines the semidirect product `SemidirectElement C` of codewords and directions,
with `(p, h) * (q, k) = (x ↦ p (x + k) + q x, h + k)`, in which the cocycle law for `Q` is the
homomorphism law for `h ↦ (Q h, h)`.
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*}

/-- A pair of directions `(h, k)` in the derivative cocycle law. -/
abbrev DerivativeCocycleView (V : Type*) :=
  V × V

/-- The identification of triples `(h, k, x)` with pairs `((h, k), x)`. -/
def derivativeCocycleViewPointEquiv :
    DerivativeCocycleSample V ≃ DerivativeCocycleView V × V where
  toFun sample := ((sample.1, sample.2.1), sample.2.2)
  invFun sample := (sample.1.1, (sample.1.2, sample.2))
  left_inv sample := by
    rfl
  right_inv sample := by
    rfl

/-- The cocycle law fails at `(h, k)` as an identity of functions:
`Q (h + k) ≠ fun x => Q h (x + k) + Q k x`. -/
def functionalCocycleFailure [Add V] [Add K]
    (Q : V → V → K) (view : DerivativeCocycleView V) : Prop :=
  Q (view.1 + view.2) ≠ fun x : V => Q view.1 (x + view.2) + Q view.2 x

/-- The pointwise cocycle law fails at `x` for the direction pair `(h, k)`. -/
def functionalCocyclePointFailure [Add V] [Add K]
    (Q : V → V → K) (view : DerivativeCocycleView V) (x : V) : Prop :=
  derivativeCocycleFailure Q view.1 view.2 x

/--
The sampled triple cocycle-failure probability is the average, over direction
pairs `(h,k)`, of pointwise failure on the fiber `x`.
-/
theorem derivativeCocycleSampleFailure_eventProb_eq_avg_view
    [Fintype V] [Add V] [Add K]
    (Q : V → V → K) :
    Probability.eventProb (derivativeCocycleSampleFailure Q) =
      Probability.avg
        (fun view : DerivativeCocycleView V =>
          Probability.eventProb (functionalCocyclePointFailure Q view)) := by
  have hequiv :
      Probability.eventProb (derivativeCocycleSampleFailure Q) =
        Probability.eventProb
          (fun sample : DerivativeCocycleView V × V =>
            functionalCocyclePointFailure Q sample.1 sample.2) := by
    exact Probability.eventProb_equiv
      (derivativeCocycleViewPointEquiv (V := V))
      (derivativeCocycleSampleFailure Q)
      (fun sample : DerivativeCocycleView V × V =>
        functionalCocyclePointFailure Q sample.1 sample.2)
      (fun sample => by
        rfl)
  rw [hequiv]
  rw [Probability.eventProb_prod_eq_avg_right]

/--
A family `Code` of functions `V → K` closed under addition (`add_mem`) and under translations
`x ↦ x + h` (`translate_mem`), with relative distance at least `distanceLower > 0`: two distinct
members differ on at least a `distanceLower` fraction of `V` (`distance`).
-/
structure FunctionCode
    (V K : Type*) [Fintype V] [AddCommGroup V] [AddCommGroup K] where
  Code : (V → K) → Prop
  distanceLower : ℝ
  distanceLower_pos : 0 < distanceLower
  add_mem : ∀ ⦃p q : V → K⦄, Code p → Code q → Code (fun x : V => p x + q x)
  translate_mem : ∀ ⦃p : V → K⦄, Code p → ∀ h : V, Code (fun x : V => p (x + h))
  distance :
    ∀ ⦃p q : V → K⦄,
      Code p → Code q → p ≠ q →
        distanceLower ≤ Probability.eventProb (fun x : V => p x ≠ q x)

namespace FunctionCode

variable [Fintype V] [AddCommGroup V] [AddCommGroup K]

/-- The right side `x ↦ Q h (x + k) + Q k x` of the cocycle law at `(h, k)`. -/
def cocycleRhs (Q : V → V → K) (view : DerivativeCocycleView V) (x : V) : K :=
  Q view.1 (x + view.2) + Q view.2 x

/-- If every `Q h` is a codeword, so is the right side of the cocycle law. -/
theorem cocycleRhs_mem (C : FunctionCode V K)
    {Q : V → V → K} (hQ : ∀ h : V, C.Code (Q h))
    (view : DerivativeCocycleView V) :
    C.Code (cocycleRhs Q view) := by
  exact C.add_mem (C.translate_mem (hQ view.1) view.2) (hQ view.2)

/--
At a functional cocycle failure, the positive code distance lower-bounds the
pointwise failure probability on the `x` fiber.
-/
theorem distance_le_point_failure_of_functional_failure
    (C : FunctionCode V K) {Q : V → V → K}
    (hQ : ∀ h : V, C.Code (Q h))
    {view : DerivativeCocycleView V}
    (hfail : functionalCocycleFailure Q view) :
    C.distanceLower ≤ Probability.eventProb (functionalCocyclePointFailure Q view) := by
  have hdist := C.distance
    (hQ (view.1 + view.2))
    (C.cocycleRhs_mem hQ view)
    hfail
  change C.distanceLower ≤ Probability.eventProb (fun x : V =>
    Q (view.1 + view.2) x ≠ cocycleRhs Q view x)
  exact hdist

/--
If every `Q h` is a codeword and the pointwise cocycle law fails with probability at most `ζ` over
uniform triples `(h, k, x)`, then the functional cocycle law fails with probability at most
`ζ / C.distanceLower` over pairs `(h, k)`.
-/
theorem functionalCocycleFailure_eventProb_le_pointFailure_div_distance
    [Nonempty V]
    (C : FunctionCode V K) {Q : V → V → K} {ζ : ℝ}
    (hQ : ∀ h : V, C.Code (Q h))
    (hpoint : Probability.eventProb (derivativeCocycleSampleFailure Q) ≤ ζ) :
    Probability.eventProb (functionalCocycleFailure Q) ≤ ζ / C.distanceLower := by
  apply Exactification.badView_eventProb_le_of_average_error
    (View := DerivativeCocycleView V) (Point := V)
    (Bad := functionalCocycleFailure Q)
    (Err := functionalCocyclePointFailure Q)
    (threshold := C.distanceLower) (ε := ζ)
  · exact C.distanceLower_pos
  · intro view hbad
    exact C.distance_le_point_failure_of_functional_failure hQ hbad
  · rw [← derivativeCocycleSampleFailure_eventProb_eq_avg_view Q]
    exact hpoint

/-- Codewords of a finite function code. -/
abbrev Codeword (C : FunctionCode V K) :=
  {p : V → K // C.Code p}

/-- Elements of the semidirect product of codewords and directions: pairs `(p, h)`. -/
abbrev SemidirectElement (C : FunctionCode V K) :=
  Codeword C × V

/--
The semidirect multiplication corresponding to the derivative cocycle law:
`(p,h) * (q,k) = (x ↦ p (x+k) + q x, h+k)`.
-/
def semidirectMul (C : FunctionCode V K)
    (a b : SemidirectElement C) : SemidirectElement C :=
  (⟨fun x : V => a.1.1 (x + b.2) + b.1.1 x,
      C.add_mem (C.translate_mem a.1.2 b.2) b.1.2⟩,
    a.2 + b.2)

/-- The semidirect-product element `(Q h, h)` attached to a candidate derivative `Q h`. -/
def semidirectOf (C : FunctionCode V K)
    (Q : V → V → K) (hQ : ∀ h : V, C.Code (Q h)) (h : V) :
    SemidirectElement C :=
  (⟨Q h, hQ h⟩, h)

/-- The map `h ↦ (Q h, h)` fails the homomorphism law at `(h, k)`. -/
def semidirectHomFailure (C : FunctionCode V K)
    (Q : V → V → K) (hQ : ∀ h : V, C.Code (Q h))
    (view : DerivativeCocycleView V) : Prop :=
  semidirectOf C Q hQ (view.1 + view.2) ≠
    semidirectMul C (semidirectOf C Q hQ view.1) (semidirectOf C Q hQ view.2)

/--
The map `h ↦ (Q h, h)` fails the homomorphism law at `(h, k)` exactly when `Q` fails the functional
cocycle law there.
-/
theorem semidirectHomFailure_iff_functionalCocycleFailure
    (C : FunctionCode V K) {Q : V → V → K}
    (hQ : ∀ h : V, C.Code (Q h)) (view : DerivativeCocycleView V) :
    semidirectHomFailure C Q hQ view ↔ functionalCocycleFailure Q view := by
  constructor
  · intro hfail heq
    apply hfail
    ext x
    · exact congrFun heq x
    · rfl
  · intro hfail heq
    apply hfail
    have hfirst := congrArg Prod.fst heq
    exact congrArg Subtype.val hfirst

/-- Probability form of `semidirectHomFailure_iff_functionalCocycleFailure`. -/
theorem semidirectHomFailure_eventProb_eq_functionalCocycleFailure
    (C : FunctionCode V K) {Q : V → V → K}
    (hQ : ∀ h : V, C.Code (Q h)) :
    Probability.eventProb (semidirectHomFailure C Q hQ) =
      Probability.eventProb (functionalCocycleFailure Q) := by
  unfold Probability.eventProb
  apply congrArg Probability.avg
  funext view
  have hiff := semidirectHomFailure_iff_functionalCocycleFailure C hQ view
  by_cases hsemi : semidirectHomFailure C Q hQ view
  · have hfunc : functionalCocycleFailure Q view := hiff.1 hsemi
    simp [hsemi, hfunc]
  · have hfunc : ¬ functionalCocycleFailure Q view := by
      intro hbad
      exact hsemi (hiff.2 hbad)
    simp [hsemi, hfunc]

end FunctionCode

end FiniteDifference

end

end Grassmann.Affine
