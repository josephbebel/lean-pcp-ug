import Slice.YoungBasis.Involution.Terminal.State
import Slice.YoungBasis.Involution.Terminal.Props
open Finset

namespace Slice

open BigOperators

/-!
# Termination of the interval-state iteration

A successful `IntervalState.step` strictly decreases the cardinality of the interval
(`IntervalState.card_lt_of_step_eq_some`), so iterating at least `I.card` times reaches a state at
which `step` returns `none` (`IntervalState.iterate_step_eq_none`). In particular
`IntervalState.terminal` is a state at which the interval-selection recursion stops
(`IntervalState.terminal_step_eq_none`).
-/

section FixedPoint

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

namespace IntervalState

/-- The interval of `step s` (if any) is `intervalStep` applied to the interval of `s`. -/
lemma map_I_step
    (s : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) :
    Option.map IntervalState.I
        (step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ s) =
      intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI := by
  classical
  -- `step` is `intervalStep` with the result packaged as a state; `.I` forgets the witness.
  unfold IntervalState.step
  dsimp
  split
  · rename_i hstep
    simp [hstep]
  · rename_i J hstep
    simp [hstep]

lemma intervalStep_eq_of_step_eq_some
    (s : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂)
    {s' : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂}
    (hs : step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ s = some s') :
    intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI = some s'.I := by
  classical
  calc
    intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI
        = Option.map IntervalState.I
            (step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ s) := by
            simpa using (map_I_step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ s).symm
    _ = some s'.I := by
          simpa using congrArg (Option.map IntervalState.I) hs

/-- A successful step strictly decreases the cardinality of the interval. -/
lemma card_lt_of_step_eq_some
    (s : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂)
    {s' : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂}
    (hs : step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ s = some s') :
    s'.I.card < s.I.card := by
  classical
  have hstep :=
    intervalStep_eq_of_step_eq_some (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ s hs
  exact
    intervalStep_card_lt_of_eq_some (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI (J := s'.I) hstep

/-- After `k ≥ s.I.card` iterations from `s`, the recursion has stopped: `step` returns `none`. -/
lemma iterate_step_eq_none
    (k : ℕ)
    (s : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂)
    (hk : s.I.card ≤ k) :
    step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂
        (iterate (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ k s) = none := by
  classical
  induction k generalizing s with
  | zero =>
      -- If `k = 0`, then `s.I.card = 0` contradicts the witness `s.hI`.
      have hIempty : s.I = ∅ := by
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have : False := by
        rcases s.hI with ⟨x, hx⟩
        have hxI :
            x ∈ s.I :=
          (mem_inDegOneVerticesIn_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := s.I)).1 hx |>.1
        simp [hIempty] at hxI
      exact (False.elim this)
  | succ k ih =>
      simp [iterate]
      cases hstep :
          step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ s with
      | none =>
          simp [hstep]
      | some s' =>
          have hlt :
              s'.I.card < s.I.card :=
            card_lt_of_step_eq_some (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ s (by simp [hstep])
          have hk' : s'.I.card ≤ k := by
            have : s'.I.card < Nat.succ k := lt_of_lt_of_le hlt hk
            exact Nat.lt_succ_iff.mp this
          simpa [hstep] using ih (s := s') hk'

/-- The recursion stops at `terminal s`: `step (terminal s) = none`. -/
lemma terminal_step_eq_none
    (s : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) :
    step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂
        (terminal (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ s) = none := by
  classical
  -- `terminal s` is `iterate s.I.card s`.
  simpa [terminal] using
    iterate_step_eq_none (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ (k := s.I.card) s le_rfl

end IntervalState

end FixedPoint

end Slice
