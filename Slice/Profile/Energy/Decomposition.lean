import Probability.Average.Basic
import Slice.Walk
import Mathlib.Basic.Real.Basic
import Slice.Card
import Slice.Lp.L2Inner
import Slice.MarkovOp
import Slice.Profile.PsiEigen
import Slice.Profile.Degree1Projection
import Slice.Profile.Degree1Span

/-!
# Energy and the walk operator

The Dirichlet energy of the Johnson walk on `Slice n m` is invariant under adding constants, so
`E(f) = E(f - μ(f))`, and satisfies the Dirichlet identity `E(f) = ⟨f, (I - P) f⟩₂`, where `P`
is the Markov operator of the walk (`dirichlet_identity`).
-/

open Finset

namespace Slice
open Probability

open BigOperators Real Slice
open scoped Slice.Markov

variable {n m : ℕ}

/-! ## The energy as a quadratic form -/

/--
The energy is invariant under adding a constant: `E(f + c) = E(f)` for `0 < m < n`, since it
is built from the differences `f S - f S'`.
-/
lemma energy_add_const (hm : 0 < m) (hmn : m < n) (f : Slice n m → ℝ) (c : ℝ) :
    energy (fun S => f S + c) = energy f := by
  have h_denom_ne : (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) ≠ 0 := by
    have h_pos := energy_denom_pos hm hmn
    have h_two_pos : (0 : ℝ) < 2 := by norm_num
    have : (2 : ℝ) * ((Fintype.card (Slice n m) : ℝ) * (m : ℝ) * (n - m : ℝ)) =
           (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) := by ring
    rw [← this]
    exact ne_of_gt (mul_pos h_two_pos h_pos)
  rw [energy_eq_of_denom_ne_zero _ h_denom_ne, energy_eq_of_denom_ne_zero f h_denom_ne]
  congr 1
  unfold edgeSum
  congr 1
  ext S
  congr 1
  ext ⟨⟨a, b⟩, hab⟩
  -- `(f S + c) - (f S' + c) = f S - f S'`
  simp only
  ring

/-- The energy of `f` equals the energy of `f - μ(f)`, for `0 < m < n`. -/
lemma energy_eq_energy_sub_mean (hm : 0 < m) (hmn : m < n) (f : Slice n m → ℝ) :
    energy f = energy (fun S => f S - mean f) := by
  calc energy f
      = energy (fun S => f S - mean f + mean f) := by
          congr 1
          ext S
          ring
    _ = energy (fun S => f S - mean f) := energy_add_const hm hmn (fun S => f S - mean f) (mean f)

/--
The Dirichlet identity: for `0 < m < n`, `energy f = ⟨f, f - P f⟩₂`.

The proof expands `(f(S) - f(S'))² = f(S)² + f(S')² - 2 f(S) f(S')` in the edge sum. The
cross terms give `⟨f, P f⟩₂`, and reindexing by the reversal `(S, (a, b)) ↦ (S', (b, a))` shows
that the `f(S')²` terms sum to the same as the `f(S)²` terms.
-/
lemma dirichlet_identity (hm : 0 < m) (hmn : m < n) (f : Slice n m → ℝ) :
    energy f = l2Inner f (fun S => f S - P f S) := by
  have h_denom : (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) ≠ 0 := by
    apply mul_ne_zero
    apply mul_ne_zero
    · norm_num
    · have := card_slice_pos (Nat.le_of_lt hmn)
      exact Nat.cast_ne_zero.mpr (ne_of_gt this)
    · apply mul_ne_zero
      · exact Nat.cast_ne_zero.mpr (ne_of_gt hm)
      · have : (n - m : ℕ) > 0 := Nat.sub_pos_of_lt hmn
        have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt hmn)).symm
        rw [this]
        exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.sub_pos_of_lt hmn))

  rw [energy_eq_of_denom_ne_zero f h_denom]

  -- the right side is `⟨f, f⟩₂ - ⟨f, P f⟩₂`
  have h_rhs : l2Inner f (fun S => f S - P f S) = l2Inner f f - l2Inner f (P f) := by
    unfold l2Inner avg
    simp only
    have h_denom_pos : (0 : ℝ) < (Fintype.card (Slice n m) : ℝ) := by
      have := card_slice_pos (Nat.le_of_lt hmn)
      exact Nat.cast_pos.mpr this
    rw [div_sub_div_same]
    congr 1
    have : (∑ S : Slice n m, f S * (f S - P f S)) =
           (∑ S : Slice n m, f S * f S) - (∑ S : Slice n m, f S * P f S) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    exact this

  rw [h_rhs]


  -- `edgeSum f = 2 m(n-m) ∑_S f(S)² - 2 m(n-m) ∑_S f(S) (P f)(S)`
  have h_edgeSum_expand : edgeSum f =
      2 * (m * (n - m) : ℝ) * (∑ S : Slice n m, f S * f S) -
      2 * (m * (n - m) : ℝ) * (∑ S : Slice n m, f S * P f S) := by
    unfold edgeSum
    -- `(f S - f S')² = f S² + f S'² - 2 f S f S'`
    conv_lhs =>
      arg 2; ext S
      arg 2; ext ab
      rw [show ∀ x y : ℝ, (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y by intros; ring]

    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

    -- each `S` has `m(n-m)` transitions
    have h1 : ∑ S : Slice n m, ∑ ab ∈ (transitions S).attach,
        (f S) ^ 2 = (m * (n - m) : ℝ) * ∑ S : Slice n m, (f S) ^ 2 := by
      conv_lhs =>
        arg 2; ext S
        rw [Finset.sum_const, Finset.card_attach, card_transitions]
      simp only [nsmul_eq_mul]
      rw [Finset.mul_sum]
      congr 1; ext S
      push_cast
      have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt hmn)).symm
      rw [this]

    -- the cross terms give `2 m(n-m) ∑_S f(S) (P f)(S)`
    have h2 : ∑ S : Slice n m, ∑ ab ∈ (transitions S).attach,
        (let hmem : (ab.1.1, ab.1.2) ∈ transitions S := by exact ab.2;
         2 * f S * f (step S ab.1.1 ab.1.2 hmem)) =
        2 * (m * (n - m) : ℝ) * ∑ S : Slice n m, f S * P f S := by
      simp only [markovOp_def, Finset.mul_sum]
      congr 1
      ext S
      simp only [mul_assoc]
      congr 1
      ext ab
      have h_ne : (m : ℝ) * (n - m : ℝ) ≠ 0 := by
        apply mul_ne_zero
        · exact Nat.cast_ne_zero.mpr (ne_of_gt hm)
        · have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt hmn)).symm
          rw [this]
          exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.sub_pos_of_lt hmn))
      have h_ne2 : (n : ℝ) - (m : ℝ) ≠ 0 := by
        have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt hmn)).symm
        rw [this]
        exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.sub_pos_of_lt hmn))
      field_simp [h_ne, h_ne2]

    -- by reversibility, each `T` is reached from exactly `m(n-m)` pairs `(S, (a, b))`
    have h3 : ∑ S : Slice n m, ∑ ab ∈ (transitions S).attach,
        (let hmem : (ab.1.1, ab.1.2) ∈ transitions S := by exact ab.2;
         (f (step S ab.1.1 ab.1.2 hmem)) ^ 2) =
        (m * (n - m) : ℝ) * ∑ S : Slice n m, (f S) ^ 2 := by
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
            · intro hxb; subst hxb; exact hab.2 hmem
            · right; exact ⟨hxa, hmem⟩

      conv_lhs =>
        arg 2; ext S
        arg 2; ext ab
        rw [show ∀ h, (f (step S ab.1.1 ab.1.2 h))^2 = (f (step S ab.1.1 ab.1.2 ab.2))^2
             by intros; rfl]

      -- reindex by `(S, (a, b)) ↦ (step S a b, (b, a))`
      have sum_rever : ∑ S : Slice n m, ∑ ab ∈ (transitions S).attach, (f (step S ab.1.1 ab.1.2 ab.2)) ^ 2 =
                       ∑ T : Slice n m, ∑ ba ∈ (transitions T).attach, (f T) ^ 2 := by
        rw [Finset.sum_sigma', Finset.sum_sigma']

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

        · intro x _; simp [Finset.mem_sigma, Finset.mem_univ]
        · intro x _; simp [Finset.mem_sigma, Finset.mem_univ]
        · intro x _
          simp only [forward, backward]
          obtain ⟨h_rev, hS⟩ := step_step_inv x.fst x.snd.val.1 x.snd.val.2 x.snd.property
          cases x with | mk S ab =>
          simp only at hS
          congr 2
          · funext; simp [hS]
          · simp [hS, Prod.mk.eta]
        · intro x _
          simp only [forward, backward]
          obtain ⟨h_rev, hS⟩ := step_step_inv x.fst x.snd.val.1 x.snd.val.2 x.snd.property
          cases x with | mk S ab =>
          simp only at hS
          congr 2
          · funext; simp [hS]
          · simp [hS, Prod.mk.eta]
        · intro x _
          simp only [forward]

      rw [sum_rever]
      calc ∑ T : Slice n m, ∑ ba ∈ (transitions T).attach, (f T) ^ 2
          = ∑ T : Slice n m, (m * (n - m) : ℝ) * (f T) ^ 2 := by
              congr 1; ext T
              simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
              rw [card_transitions T]
              push_cast
              rw [Nat.cast_sub (le_of_lt hmn)]
        _ = (m * (n - m) : ℝ) * ∑ T : Slice n m, (f T) ^ 2 := by
              rw [← Finset.mul_sum]

    rw [h1, h2, h3]
    ring_nf

  rw [h_edgeSum_expand]

  unfold l2Inner avg
  rw [div_sub_div_same]

  have h_card_ne : (Fintype.card (Slice n m) : ℝ) ≠ 0 := by
    have := card_slice_pos (Nat.le_of_lt hmn)
    exact Nat.cast_ne_zero.mpr (ne_of_gt this)
  have h_ne2 : (n : ℝ) - (m : ℝ) ≠ 0 := by
    have : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := (Nat.cast_sub (le_of_lt hmn)).symm
    rw [this]
    exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.sub_pos_of_lt hmn))
  field_simp [h_denom, h_card_ne, h_ne2]


end Slice
