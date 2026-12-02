import Mathlib.Analysis.Complex.Circle
import Grassmann.BilinearForms.Phase.FlatIdentity

/-!
# Multiplicative phase polynomials

Phase polynomials on an additive group `G`: a function `ψ : G → Circle` has phase degree at
most `d` if all its `(d+1)`-fold multiplicative derivatives `Δ_h ψ(x) = ψ(x + h) ψ(x)⁻¹` are
identically one. This file proves the algebraic closure properties of this notion (constants,
products, inverses, translations, pullbacks along additive maps, and the drop of degree under
differentiation), the characterization of degree zero as constant, and that the top derivative
of a phase is constant. It also packages the derivative phase `exp(π i D_t a(z))` as a
`Circle`-valued function.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The multiplicative derivative `Δ_h ψ(x) = ψ(x + h) ψ(x)⁻¹` of a unit-circle-valued
function. -/
def multiplicativeDerivative {G : Type*} [Add G] (h : G) (ψ : G → Circle) (x : G) : Circle :=
  ψ (x + h) * (ψ x)⁻¹

/-- Additivity of the derivative direction, with the first derivative translated by the second. -/
theorem multiplicativeDerivative_add {G : Type*} [AddCommSemigroup G]
    (h k : G) (ψ : G → Circle) :
    multiplicativeDerivative (h + k) ψ =
      fun x => multiplicativeDerivative h ψ (x + k) * multiplicativeDerivative k ψ x := by
  funext x
  simp [multiplicativeDerivative, add_comm, add_left_comm]

/-- Iterated multiplicative derivatives, applied from the head of the direction list. -/
def iteratedMultiplicativeDerivative {G : Type*} [Add G] :
    List G → (G → Circle) → G → Circle
  | [], ψ => ψ
  | h :: hs, ψ => iteratedMultiplicativeDerivative hs (multiplicativeDerivative h ψ)

/-- A phase has degree at most `d` when every `(d+1)`-fold derivative is one. -/
def PhaseDegreeAtMost {G : Type*} [Add G] (d : ℕ) (ψ : G → Circle) : Prop :=
  ∀ hs : List G, hs.length = d + 1 → ∀ x, iteratedMultiplicativeDerivative hs ψ x = 1

@[simp] theorem multiplicativeDerivative_const {G : Type*} [Add G]
    (h : G) (c : Circle) :
    multiplicativeDerivative h (fun _ : G => c) = fun _ => 1 := by
  funext x
  simp [multiplicativeDerivative]

@[simp] theorem iteratedMultiplicativeDerivative_one {G : Type*} [Add G]
    (hs : List G) :
    iteratedMultiplicativeDerivative hs (fun _ : G => 1) = fun _ => 1 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      simp only [iteratedMultiplicativeDerivative, multiplicativeDerivative_const]
      exact ih

/-- Constant phases have every nonnegative phase-degree bound. -/
theorem phaseDegreeAtMost_const {G : Type*} [Add G] (d : ℕ) (c : Circle) :
    PhaseDegreeAtMost d (fun _ : G => c) := by
  intro hs hlen x
  have hne : hs ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  obtain ⟨h, hs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [iteratedMultiplicativeDerivative, multiplicativeDerivative_const]
  rw [iteratedMultiplicativeDerivative_one]

theorem multiplicativeDerivative_mul {G : Type*} [Add G] (h : G) (ψ φ : G → Circle) :
    multiplicativeDerivative h (fun x => ψ x * φ x) =
      fun x => multiplicativeDerivative h ψ x * multiplicativeDerivative h φ x := by
  funext x
  simp [multiplicativeDerivative]
  ac_rfl

theorem iteratedMultiplicativeDerivative_mul {G : Type*} [Add G]
    (hs : List G) (ψ φ : G → Circle) :
    iteratedMultiplicativeDerivative hs (fun x => ψ x * φ x) =
      fun x => iteratedMultiplicativeDerivative hs ψ x *
        iteratedMultiplicativeDerivative hs φ x := by
  induction hs generalizing ψ φ with
  | nil => rfl
  | cons h hs ih =>
      simp only [iteratedMultiplicativeDerivative]
      rw [multiplicativeDerivative_mul]
      exact ih _ _

/-- Phase degree is closed under pointwise products. -/
theorem PhaseDegreeAtMost.mul {G : Type*} [Add G] {d : ℕ} {ψ φ : G → Circle}
    (hψ : PhaseDegreeAtMost d ψ) (hφ : PhaseDegreeAtMost d φ) :
    PhaseDegreeAtMost d (fun x => ψ x * φ x) := by
  intro hs hlen x
  rw [iteratedMultiplicativeDerivative_mul]
  change iteratedMultiplicativeDerivative hs ψ x *
    iteratedMultiplicativeDerivative hs φ x = 1
  rw [hψ hs hlen x, hφ hs hlen x]
  simp

/-- Multiplying a phase by a constant scalar preserves its phase-degree bound. -/
theorem phaseDegreeAtMost_const_mul {G : Type*} [Add G] {d : ℕ} {ψ : G → Circle}
    (hψ : PhaseDegreeAtMost d ψ) (c : Circle) :
    PhaseDegreeAtMost d (fun x => c * ψ x) :=
  (phaseDegreeAtMost_const d c).mul hψ

/-- A finite pointwise product of degree-`d` phases again has degree at most `d`. -/
theorem phaseDegreeAtMost_finset_prod {G ι : Type*} [Add G]
    {d : ℕ} (s : Finset ι) (ψ : ι → G → Circle)
    (hψ : ∀ i ∈ s, PhaseDegreeAtMost d (ψ i)) :
    PhaseDegreeAtMost d (fun x => ∏ i ∈ s, ψ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
      exact phaseDegreeAtMost_const d 1
  | @insert i s hi ih =>
      rw [show (fun x => ∏ j ∈ insert i s, ψ j x) =
          fun x => ψ i x * ∏ j ∈ s, ψ j x by
        funext x
        simp [hi]]
      apply PhaseDegreeAtMost.mul
      · exact hψ i (Finset.mem_insert_self i s)
      · apply ih
        intro j hj
        exact hψ j (Finset.mem_insert_of_mem hj)

/-- Degree-zero phases on an additive group are exactly the constant phases. -/
theorem phaseDegreeAtMost_zero_iff_const {G : Type*} [AddGroup G] (ψ : G → Circle) :
    PhaseDegreeAtMost 0 ψ ↔ ∃ c : Circle, ψ = fun _ => c := by
  constructor
  · intro hψ
    refine ⟨ψ 0, ?_⟩
    funext x
    have h := hψ [x] (by simp) 0
    change ψ (0 + x) * (ψ 0)⁻¹ = 1 at h
    rw [zero_add] at h
    exact mul_inv_eq_one.mp h
  · rintro ⟨c, rfl⟩
    exact phaseDegreeAtMost_const 0 c

theorem multiplicativeDerivative_inv {G : Type*} [Add G] (h : G) (ψ : G → Circle) :
    multiplicativeDerivative h (fun x => (ψ x)⁻¹) =
      fun x => (multiplicativeDerivative h ψ x)⁻¹ := by
  funext x
  simp [multiplicativeDerivative]
  rw [mul_comm]

theorem iteratedMultiplicativeDerivative_inv {G : Type*} [Add G]
    (hs : List G) (ψ : G → Circle) :
    iteratedMultiplicativeDerivative hs (fun x => (ψ x)⁻¹) =
      fun x => (iteratedMultiplicativeDerivative hs ψ x)⁻¹ := by
  induction hs generalizing ψ with
  | nil => rfl
  | cons h hs ih =>
      simp only [iteratedMultiplicativeDerivative]
      rw [multiplicativeDerivative_inv]
      exact ih _

/-- Phase degree is closed under pointwise inverses. -/
theorem PhaseDegreeAtMost.inv {G : Type*} [Add G] {d : ℕ} {ψ : G → Circle}
    (hψ : PhaseDegreeAtMost d ψ) :
    PhaseDegreeAtMost d (fun x => (ψ x)⁻¹) := by
  intro hs hlen x
  rw [iteratedMultiplicativeDerivative_inv]
  change (iteratedMultiplicativeDerivative hs ψ x)⁻¹ = 1
  rw [hψ hs hlen x]
  simp

/-- Translation of a phase function. -/
def translatePhase {G : Type*} [Add G] (a : G) (ψ : G → Circle) : G → Circle :=
  fun x => ψ (x + a)

theorem multiplicativeDerivative_translate {G : Type*} [AddCommSemigroup G]
    (h a : G) (ψ : G → Circle) :
    multiplicativeDerivative h (translatePhase a ψ) =
      translatePhase a (multiplicativeDerivative h ψ) := by
  funext x
  simp [multiplicativeDerivative, translatePhase, add_assoc, add_left_comm]
  apply congrArg ψ
  ac_rfl

theorem iteratedMultiplicativeDerivative_translate {G : Type*} [AddCommSemigroup G]
    (hs : List G) (a : G) (ψ : G → Circle) :
    iteratedMultiplicativeDerivative hs (translatePhase a ψ) =
      translatePhase a (iteratedMultiplicativeDerivative hs ψ) := by
  induction hs generalizing ψ with
  | nil => rfl
  | cons h hs ih =>
      simp only [iteratedMultiplicativeDerivative]
      rw [multiplicativeDerivative_translate]
      exact ih _

/-- Phase degree is invariant under translations. -/
theorem PhaseDegreeAtMost.translate {G : Type*} [AddCommSemigroup G]
    {d : ℕ} {ψ : G → Circle} (hψ : PhaseDegreeAtMost d ψ) (a : G) :
    PhaseDegreeAtMost d (translatePhase a ψ) := by
  intro hs hlen x
  rw [iteratedMultiplicativeDerivative_translate]
  exact hψ hs hlen (x + a)

/-- Multiplicative differentiation lowers phase degree by one. -/
theorem PhaseDegreeAtMost.derivative {G : Type*} [Add G]
    {d : ℕ} {ψ : G → Circle} (hψ : PhaseDegreeAtMost (d + 1) ψ) (h : G) :
    PhaseDegreeAtMost d (multiplicativeDerivative h ψ) := by
  intro hs hlen x
  exact hψ (h :: hs) (by simp [hlen]) x

/-- A phase has degree at most `d+1` exactly when all first derivatives have degree at most `d`. -/
theorem phaseDegreeAtMost_succ_iff_derivatives {G : Type*} [Add G]
    (d : ℕ) (ψ : G → Circle) :
    PhaseDegreeAtMost (d + 1) ψ ↔
      ∀ h, PhaseDegreeAtMost d (multiplicativeDerivative h ψ) := by
  constructor
  · intro hdegree h
    exact hdegree.derivative h
  · intro hderivatives hs hlen x
    rcases hs with _ | ⟨h, hs⟩
    · simp at hlen
    · exact hderivatives h hs (by simp at hlen ⊢; omega) x

/-- Taking as many derivatives as the degree bound produces a constant top derivative. -/
theorem iteratedMultiplicativeDerivative_eq_const_of_degree_length
    {G : Type*} [AddCommGroup G] (hs : List G) (ψ : G → Circle)
    (hψ : PhaseDegreeAtMost hs.length ψ) :
    ∃ c : Circle, iteratedMultiplicativeDerivative hs ψ = fun _ => c := by
  induction hs generalizing ψ with
  | nil =>
      exact (phaseDegreeAtMost_zero_iff_const ψ).mp hψ
  | cons h hs ih =>
      simp only [iteratedMultiplicativeDerivative]
      apply ih
      exact hψ.derivative h

/-- A top derivative is unaffected by translating the phase basepoint. -/
theorem iteratedMultiplicativeDerivative_translate_eq_self_of_degree_length
    {G : Type*} [AddCommGroup G] (hs : List G) (a : G) (ψ : G → Circle)
    (hψ : PhaseDegreeAtMost hs.length ψ) :
    iteratedMultiplicativeDerivative hs (translatePhase a ψ) =
      iteratedMultiplicativeDerivative hs ψ := by
  rw [iteratedMultiplicativeDerivative_translate]
  obtain ⟨c, hc⟩ := iteratedMultiplicativeDerivative_eq_const_of_degree_length hs ψ hψ
  rw [hc]
  rfl

/-- Pull a phase back along an additive homomorphism. -/
def pullbackPhase {G H : Type*} [AddMonoid G] [AddMonoid H]
    (L : H →+ G) (ψ : G → Circle) : H → Circle :=
  fun x => ψ (L x)

theorem multiplicativeDerivative_pullback {G H : Type*}
    [AddMonoid G] [AddMonoid H] (L : H →+ G) (h : H) (ψ : G → Circle) :
    multiplicativeDerivative h (pullbackPhase L ψ) =
      pullbackPhase L (multiplicativeDerivative (L h) ψ) := by
  funext x
  simp [multiplicativeDerivative, pullbackPhase]

theorem iteratedMultiplicativeDerivative_pullback {G H : Type*}
    [AddMonoid G] [AddMonoid H] (L : H →+ G) (hs : List H) (ψ : G → Circle) :
    iteratedMultiplicativeDerivative hs (pullbackPhase L ψ) =
      pullbackPhase L (iteratedMultiplicativeDerivative (hs.map L) ψ) := by
  induction hs generalizing ψ with
  | nil => rfl
  | cons h hs ih =>
      simp only [iteratedMultiplicativeDerivative, List.map_cons]
      rw [multiplicativeDerivative_pullback]
      exact ih _

/-- Phase degree is preserved by additive, hence in particular linear, pullback. -/
theorem PhaseDegreeAtMost.pullback {G H : Type*} [AddMonoid G] [AddMonoid H]
    {d : ℕ} {ψ : G → Circle} (hψ : PhaseDegreeAtMost d ψ) (L : H →+ G) :
    PhaseDegreeAtMost d (pullbackPhase L ψ) := by
  intro hs hlen x
  rw [iteratedMultiplicativeDerivative_pullback]
  exact hψ (hs.map L) (by simp [hlen]) (L x)

/-- The derivative phase `z ↦ exp(π i D_t a(z))` (`derivativePhase`) as a
unit-circle-valued function. -/
def derivativeUnitPhase {q : ℕ} (a : (Fin q → F2) → ℝ) (t : Fin q → F2) :
    (Fin q → F2) → Circle :=
  fun z => ⟨derivativePhase a t z, by
    change dist (derivativePhase a t z) 0 = 1
    simpa only [dist_zero_right] using norm_derivativePhase a t z⟩

@[simp] theorem derivativeUnitPhase_coe {q : ℕ} (a : (Fin q → F2) → ℝ)
    (t z : Fin q → F2) :
    ((derivativeUnitPhase a t z : Circle) : ℂ) = derivativePhase a t z := by
  rfl

end
end Grassmann.BilinearForms
