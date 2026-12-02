import UniqueGames.DKKMS.AgreementTest.Assignment
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic

/-!
# The degree-2 shortcode graph and its consistency tests

This file follows Section 1.3 of Barak–Kothari–Steurer (BKS), *Small-Set Expansion in Shortcode
Graph and the 2-to-2 Conjecture*.

The vertices are `ell × n` matrices over `F2`. Distinct vertices are adjacent when
their difference has rank one. The tests sample `M`, `a`, and `b` uniformly and
use the perturbation `step M a b = M + a bᵀ`, whose difference from `M` has rank at
most one. A zero `a` or `b` gives a self-loop.

The degree-2 consistency test accepts when `F(M + a bᵀ) ∈ {F(M), F(M) + a}`;
the unique variant accepts when `F(M + a bᵀ) = F(M)`. This module defines both tests
and proves that affine labelings pass the degree-2 test with probability `1` (`acc_affine`).
The identity `step_mulVec : step M a b *ᵥ h = M *ᵥ h + (b ⬝ᵥ h) • a` is the algebra behind the
uniquifying lemma `UniqueGames.BKS.uniquifying`.

The comparison with the Grassmann test uses the chart identities in
`UniqueGames.BKS.Chart.Homomorphism`, random-basis incidence estimates, and the fixed-flag
decoder transport in `UniqueGames.BKS.GrassmannTest.DecoderFixedFlag`;
`UniqueGames.BKS.mainHypothesis` combines these results.
-/

noncomputable section

namespace UniqueGames.BKS



open scoped Matrix
open Boolean

/-! ## Vertices -/

/-- Vertices of the degree-2 shortcode graph: `ℓ × n` matrices over `F₂`. -/
abbrev Mat (ell n : ℕ) : Type := Matrix (Fin ell) (Fin n) F2

variable {ell n : ℕ}

/-- The rank-one perturbation `M + a bᵀ` used to sample a neighbour. -/
def step (M : Mat ell n) (a : Fin ell → F2) (b : Fin n → F2) : Mat ell n :=
  M + Matrix.vecMulVec a b

@[simp] theorem step_apply (M : Mat ell n) (a : Fin ell → F2) (b : Fin n → F2) (i j) :
    step M a b i j = M i j + a i * b j :=
  rfl

@[simp] theorem step_zero_left (M : Mat ell n) (b : Fin n → F2) : step M 0 b = M := by
  simp [step]

@[simp] theorem step_zero_right (M : Mat ell n) (a : Fin ell → F2) : step M a 0 = M := by
  ext i j
  change M i j + a i * 0 = M i j
  simp

/-- The rank-one perturbation acts on `M *ᵥ h` by the scalar `⟪b, h⟫`. This identity is what
makes the uniquifying lemma (`uniquifying`) work. -/
theorem step_mulVec (M : Mat ell n) (a : Fin ell → F2) (b h : Fin n → F2) :
    step M a b *ᵥ h = M *ᵥ h + (b ⬝ᵥ h) • a := by
  simp [step, Matrix.add_mulVec, Matrix.vecMulVec_mulVec]

/-! ## Labelings and the two tests -/

/-- A labeling strategy for the shortcode graph: a symbol of `F₂^ℓ` per matrix. -/
abbrev Labeling (ell n : ℕ) : Type := Mat ell n → (Fin ell → F2)

/-- The affine labeling `M ↦ M z + u`.  These are the intended (codeword) strategies. -/
def affine (z : Fin n → F2) (u : Fin ell → F2) : Labeling ell n :=
  fun M => M *ᵥ z + u

@[simp] theorem affine_apply (z : Fin n → F2) (u : Fin ell → F2) (M : Mat ell n) :
    affine z u M = M *ᵥ z + u :=
  rfl

open Boolean
open Classical in
/-- Acceptance of the degree-2 shortcode consistency test on one triple: the constraint is
`2`-to-`2`, accepting either of the two admissible values. -/
def AcceptsPair (F : Labeling ell n) (M : Mat ell n) (a : Fin ell → F2) (b : Fin n → F2) :
    Prop :=
  F (step M a b) = F M ∨ F (step M a b) = F M + a

open Boolean
open Classical in
/-- Acceptance of the unique variant of the test on one triple. -/
def AcceptsUnique (F : Labeling ell n) (M : Mat ell n) (a : Fin ell → F2) (b : Fin n → F2) :
    Prop :=
  F (step M a b) = F M

theorem AcceptsUnique.acceptsPair {F : Labeling ell n} {M : Mat ell n} {a : Fin ell → F2}
    {b : Fin n → F2} (h : AcceptsUnique F M a b) : AcceptsPair F M a b :=
  Or.inl h

/-- The sample space of the tests: a matrix together with the two vectors defining the
rank-one step. -/
abbrev Sample (ell n : ℕ) : Type := Mat ell n × (Fin ell → F2) × (Fin n → F2)

open Classical in
/-- Success probability of the degree-2 shortcode consistency test. -/
def acc (F : Labeling ell n) : ℝ :=
  Probability.avg fun p : Sample ell n => if AcceptsPair F p.1 p.2.1 p.2.2 then (1 : ℝ) else 0

open Boolean
open Classical in
/-- Success probability of the unique variant of the test. -/
def accUnique (F : Labeling ell n) : ℝ :=
  Probability.avg fun p : Sample ell n => if AcceptsUnique F p.1 p.2.1 p.2.2 then (1 : ℝ) else 0

theorem accUnique_le_acc (F : Labeling ell n) : accUnique F ≤ acc F := by
  classical
  refine Probability.avg_le_avg ?_
  intro p
  by_cases h : AcceptsUnique F p.1 p.2.1 p.2.2
  · rw [ite_eq_left h, ite_eq_left h.acceptsPair]
  · rw [ite_eq_right h]
    split <;> norm_num

/-! ## Completeness -/

/-- **Completeness, pointwise.** The affine labeling `M ↦ M z + u` passes the
`2`-to-`2` test on every sample. -/
theorem acceptsPair_affine (z : Fin n → F2) (u : Fin ell → F2) (M : Mat ell n)
    (a : Fin ell → F2) (b : Fin n → F2) :
    AcceptsPair (affine z u) M a b := by
  classical
  have hstep : affine z u (step M a b) = affine z u M + (b ⬝ᵥ z) • a := by
    simp only [affine_apply, step_mulVec]
    abel
  have hscalar : (b ⬝ᵥ z) = 0 ∨ (b ⬝ᵥ z) = 1 := by
    exact (by decide : ∀ x : F2, x = 0 ∨ x = 1) (b ⬝ᵥ z)
  rcases hscalar with h0 | h1
  · left
    rw [hstep, h0]
    simp
  · right
    rw [hstep, h1]
    simp

/-- **Completeness.** Every affine labeling passes the degree-2 shortcode consistency
test with probability `1`. -/
theorem acc_affine (z : Fin n → F2) (u : Fin ell → F2) :
    acc (affine (ell := ell) z u) = 1 := by
  classical
  have : ∀ p : Sample ell n,
      (if AcceptsPair (affine (ell := ell) z u) p.1 p.2.1 p.2.2 then (1 : ℝ) else 0) = 1 :=
    fun p => ite_eq_left (acceptsPair_affine z u p.1 p.2.1 p.2.2)
  calc acc (affine (ell := ell) z u)
      = Probability.avg (fun _ : Sample ell n => (1 : ℝ)) := Probability.avg_eq_of_const this
    _ = 1 := Probability.avg_const 1

end UniqueGames.BKS
