import Probability.Average.Basic
import Slice.Walk
import Slice.Lp.L2Inner

namespace Slice
open BigOperators Finset Probability.Finset

variable {n m : ℕ} [DecidableEq (Fin n)]

/-!
# The Johnson-walk Markov operator

The one-step Markov operator `markovOp` of the Johnson walk on `Slice n m` (scoped notation `P`)
and its self-adjointness with respect to the uniform measure.
-/

/--
The one-step Markov operator of the Johnson walk on `Slice n m`, as a linear map.

The walk picks `(a, b) ∈ S × Sᶜ` uniformly and moves to `S' = S - a + b`, so

  (Pf)(S) := 1/(m(n-m)) · ∑_{a∈S} ∑_{b∉S} f(S - a + b).

It is a linear map so that polynomials in it (used for spectral projections) are available.
Here `n` is the size of the ground set and `m` the size of the subsets.
-/
noncomputable def markovOpLinear : (Slice n m → ℝ) →ₗ[ℝ] (Slice n m → ℝ) where
  toFun f S := ((m : ℝ) * (n - m : ℝ))⁻¹ *
    ∑ ab ∈ (transitions S).attach,
      f (step S ab.1.1 ab.1.2 ab.2)
  map_add' := by
    intros f g
    ext S
    simp only [Pi.add_apply]
    conv_lhs => rw [Finset.sum_add_distrib]
    rw [mul_add]
  map_smul' := by
    intros c f
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

/-- The Markov operator `markovOpLinear` as a plain function. -/
noncomputable abbrev markovOp (f : Slice n m → ℝ) (S : Slice n m) : ℝ := markovOpLinear f S

-- Namespace holding the `P` notation for `markovOp`, kept `scoped` so it does not leak into
-- every file that (transitively) imports `Slice.MarkovOp`.  Files that want to write `P f`
-- for `markovOp f` should `open scoped Slice.Markov`.
namespace Markov
scoped notation "P" => markovOp
end Markov

open scoped Slice.Markov
open Probability

@[simp] lemma markovOpLinear_apply (f : Slice n m → ℝ) (S : Slice n m) :
    markovOpLinear f S = markovOp f S := rfl

/-- The explicit formula for `markovOp`. -/
lemma markovOp_def (f : Slice n m → ℝ) (S : Slice n m) :
    markovOp f S = ((m : ℝ) * (n - m : ℝ))⁻¹ *
      ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2) := rfl

/--
Self-adjointness of the Markov operator: the Johnson walk is reversible with respect to the
uniform measure, so `⟨f, Pg⟩₂ = ⟨Pf, g⟩₂`.

The proof reindexes the double sum by the involution `(S, a, b) ↦ (S', b, a)`, `S' = S - a + b`.
-/
lemma markov_selfAdjoint (f g : Slice n m → ℝ) :
    l2Inner f (P g) = l2Inner (P f) g := by
  -- reversibility of `step`
  have step_in : ∀ (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S),
      b ∈ (step S a b h : Finset (Fin n)) := by
    intro S a b h
    unfold step Slice.swap
    simp [mem_transitions.mp h]

  have step_not_in : ∀ (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S),
      a ∉ (step S a b h : Finset (Fin n)) := by
    intro S a b h
    have hab := mem_transitions.mp h
    unfold step Slice.swap
    simp [hab]
    intro heq
    subst heq
    exact hab.2 hab.1

  have step_step_inv : ∀ (S : Slice n m) (a b : Fin n) (h : (a, b) ∈ transitions S),
      let S' := step S a b h
      ∃ (h' : (b, a) ∈ transitions S'),
        step S' b a h' = S := by
    intro S a b h
    let S' := step S a b h
    have hab := mem_transitions.mp h
    have h' : (b, a) ∈ transitions S' := by
      rw [mem_transitions]
      exact ⟨step_in S a b h, step_not_in S a b h⟩
    use h'
    -- `step (step S a b h) b a h' = S`, since `(((S \ {a}) ∪ {b}) \ {b}) ∪ {a} = S`
    ext x
    simp only [step, Slice.swap, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hmem
      cases hmem with
      | inl heq => subst heq; exact hab.1
      | inr h_and =>
        obtain ⟨hxb, hmem2⟩ := h_and
        cases hmem2 with
        | inl heq => subst heq; exfalso; exact hxb rfl
        | inr h_and2 =>
          obtain ⟨_, hxS⟩ := h_and2
          exact hxS
    · intro hmem
      by_cases hxa : x = a
      · left; exact hxa
      · right
        constructor
        · intro hxb
          subst hxb
          exact hab.2 hmem
        · right
          exact ⟨hxa, hmem⟩

  unfold l2Inner avg
  simp only [markovOp_def]
  congr 1


  have h_lhs : ∑ S : Slice n m, f S * (((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ * (∑ ab ∈ (transitions S).attach, g (step S ab.1.1 ab.1.2 ab.2)))
      = ∑ S : Slice n m, ∑ ab ∈ (transitions S).attach, f S * g (step S ab.1.1 ab.1.2 ab.2) * ((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ := by
    congr 1
    ext S
    calc f S * (((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ * ∑ ab ∈ (transitions S).attach, g (step S ab.1.1 ab.1.2 ab.2))
      _ = (f S * ((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹) * ∑ ab ∈ (transitions S).attach, g (step S ab.1.1 ab.1.2 ab.2) := by ring
      _ = ∑ ab ∈ (transitions S).attach, (f S * ((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹) * g (step S ab.1.1 ab.1.2 ab.2) := by rw [Finset.mul_sum]
      _ = ∑ ab ∈ (transitions S).attach, f S * g (step S ab.1.1 ab.1.2 ab.2) * ((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ := by congr 1; ext ab; ring

  have h_rhs : ∑ S : Slice n m, (((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ * (∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2))) * g S
      = ∑ S : Slice n m, ∑ ab ∈ (transitions S).attach, g S * f (step S ab.1.1 ab.1.2 ab.2) * ((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ := by
    congr 1
    ext S
    calc (((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ * ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2)) * g S
      _ = (((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ * g S) * ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2) := by ring
      _ = ∑ ab ∈ (transitions S).attach, (((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ * g S) * f (step S ab.1.1 ab.1.2 ab.2) := by rw [Finset.mul_sum]
      _ = ∑ ab ∈ (transitions S).attach, g S * f (step S ab.1.1 ab.1.2 ab.2) * ((m : ℝ) * ((n : ℝ) - (m : ℝ)))⁻¹ := by congr 1; ext ab; ring

  rw [h_lhs, h_rhs]

  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm

  -- the involution `(S, (a, b)) ↦ (step S a b, (b, a))`
  let forward := fun (x : (S : Slice n m) × {ab // ab ∈ transitions S}) (_ : x ∈ Finset.univ.sigma fun S => (transitions S).attach) =>
    let S := x.fst
    let ab := x.snd.val
    let hab := x.snd.property
    let a := ab.1
    let b := ab.2
    let S' := step S a b hab
    have hab' : (b, a) ∈ transitions S' := by
      rw [mem_transitions]
      exact ⟨step_in S a b hab, step_not_in S a b hab⟩
    (⟨S', ⟨(b, a), hab'⟩⟩ : (S' : Slice n m) × {ab' // ab' ∈ transitions S'})

  let backward := forward

  refine Finset.sum_bij'
    forward
    backward
    ?_ ?_ ?_ ?_ ?_

  · intro x _
    simp [Finset.mem_sigma, Finset.mem_univ]

  · intro x _
    simp [Finset.mem_sigma, Finset.mem_univ]

  · intro x _
    simp only [forward, backward]
    obtain ⟨h_rev, hS⟩ := step_step_inv x.fst x.snd.val.1 x.snd.val.2 x.snd.property
    cases x with | mk S ab =>
    simp only at hS
    congr 2
    · funext
      simp [hS]
    · simp [hS, Prod.mk.eta]

  · intro x _
    simp only [forward, backward]
    obtain ⟨h_rev, hS⟩ := step_step_inv x.fst x.snd.val.1 x.snd.val.2 x.snd.property
    cases x with | mk S ab =>
    simp only at hS
    congr 2
    · funext
      simp [hS]
    · simp [hS, Prod.mk.eta]

  · intro x _
    simp only [forward]
    obtain ⟨h_rev, hS⟩ := step_step_inv x.fst x.snd.val.1 x.snd.val.2 x.snd.property
    rw [hS]
    ring
end Slice
