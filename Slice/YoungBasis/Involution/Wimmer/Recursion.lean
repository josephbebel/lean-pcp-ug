import Slice.YoungBasis.QuadraticGraph.IntervalSelection
import Slice.YoungBasis.Involution.Wimmer.Interval
import Slice.YoungBasis.Involution.Terminal.State
open Finset

namespace Slice

open BigOperators

/-!
# Wimmer–Friedgut terminal interval selection

This file defines the terminal interval `terminalIntervalWF` and its reversal permutation
`terminalPermWF`, used in the sign-reversing involution of the proof of Theorem 3.1 of Filmus,
*Orthogonal basis for functions over a slice of the Boolean hypercube* (an argument the paper
attributes to Wimmer and Friedgut).

The recursion, following the paper:
* Start from the chosen component; if it is a cycle, remove its maximum vertex
  to obtain a path (`initialInterval`).
* While the current interval has an even number of edges (equivalently, an odd number
  of vertices, since it is a path), let `M` be its maximum vertex, write the
  interval as `J → M ← K` (subintervals on the two sides of `M`), and pick the next
  interval among `J,K` according to the paper's rule:
  - if one side is empty, take the other side (it has an even number of vertices, so the
    recursion stops there);
  - otherwise, take a side containing an in-degree-one vertex, breaking ties by larger max.

The branching decisions are made with classical decidability, so the selection is a
deterministic function of the interval.

The first half of the file sets up a different recursion on states `WFState`, which repeatedly
removes the maximal eligible vertex (`WFState.step`, `terminalState`). It is separate from
`terminalIntervalWF`/`terminalPermWF`, which use the interval recursion `stepIntervalWF`.
-/

namespace WimmerTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-! ### Recursion state -/

/-- A recursion state is a vertex finset `I` together with a witness that it contains
an in-degree-one vertex. -/
structure WFState where
  I : Finset (Fin n)
  hI :
    (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ (I := I)).Nonempty

namespace WFState

lemma I_nonempty (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) :
    s.I.Nonempty := by
  rcases s.hI with ⟨x, hx⟩
  exact ⟨x, (mem_inDegOneVerticesIn_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ (I := s.I)).1 hx |>.1⟩

/-- The maximal eligible vertex in the current interval. -/
noncomputable def M
    (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) : Fin n :=
  chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI

lemma M_mem
    (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) :
    s.M (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hdisj₁ hdisj₂ ∈ s.I := by
  classical
  simpa [WFState.M] using
    IntervalState.chosenMaxVertexIn_mem (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI

/-- The "remove max" finset `I.erase M`. -/
noncomputable def Ierase
    (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) : Finset (Fin n) :=
  s.I.erase (s.M (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hdisj₁ hdisj₂)

/-! ### One step -/

/-- One step of the eligible-vertex recursion: remove the maximal eligible vertex `M` of `I`.
If `I.erase M` still contains an in-degree-one vertex, continue with the chosen component of
`I.erase M` (the component of its maximal eligible vertex); otherwise stop and return `none`.

The paper's stopping rule (an odd number of edges) is not part of this step. -/
noncomputable def step
    (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) :
    Option (WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) :=
  by
    classical
    let I' := s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂
    by_cases hI' :
        (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ (I := I')).Nonempty
    · -- Continue inside the chosen component of `I'`.
      refine some ?_
      refine ⟨chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I' hI', ?_⟩
      -- This chosen component still contains an `inDegOne` vertex.
      simpa using
        IntervalState.inDegOneVerticesIn_nonempty_chosenComponentIn
          (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I' hI'
    · exact none

/-- A step that does not stop strictly decreases the size of the interval. -/
lemma card_lt_of_step_eq_some
    (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂)
    {s' : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂}
    (hs : s.step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ = some s') :
    s'.I.card < s.I.card := by
  classical
  -- Unfold `step`; the `some` result forces the `hI'` branch.
  have hI' :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂
            (I := s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂)).Nonempty := by
    -- If the remainder had no in-degree-one vertex, `step` would be `none`.
    unfold WFState.step at hs
    dsimp at hs
    by_contra hI'
    simp [hI'] at hs
  have hIeq :
      s'.I =
        chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂
          (s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂)
          hI' := by
    -- In the `hI'` branch, `step` constructs the state with `.I = chosenComponentIn ...`.
    unfold WFState.step at hs
    dsimp at hs
    have hs' :
        some
            ⟨chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂
                (s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂)
                hI',
              IntervalState.inDegOneVerticesIn_nonempty_chosenComponentIn
                (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂
                (s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂)
                hI'⟩ = some s' := by
      simpa [hI'] using hs
    -- Recover the underlying state-equality (proof fields are in `Prop`, so definitional).
    have hstate :
        (⟨chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂
              (s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂)
              hI',
            IntervalState.inDegOneVerticesIn_nonempty_chosenComponentIn
              (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂
              (s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂)
              hI'⟩ :
          WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) =
          s' :=
      Option.some.inj hs'
    simp [hstate.symm]
  -- The chosen component is inside `I.erase M`, which is strictly smaller than `I`.
  have hsub :
      chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂
          (s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂)
          hI' ⊆
        s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ := by
    simpa [WFState.Ierase] using
      IntervalState.chosenComponentIn_subset (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂
        (I := s.Ierase (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂)
        (hI := hI')
  have hMmem : s.M (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ ∈ s.I :=
    s.M_mem (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂
  have hcard_erase : (s.I.erase (s.M (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂)).card < s.I.card :=
    Finset.card_erase_lt_of_mem hMmem
  simpa [hIeq] using
    (lt_of_le_of_lt (Finset.card_le_card hsub) (by simpa [WFState.Ierase] using hcard_erase))

/-! ### Fuel-bounded iteration -/

/-- `iterate k s` applies `step` up to `k` times, stopping at the first state where `step`
returns `none`. -/
noncomputable def iterate :
    ℕ →
      WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ →
        WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂
  | 0, s => s
  | Nat.succ k, s =>
      match s.step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ with
      | none => s
      | some s' => iterate k s'

/-- The terminal state reached from `s`: `iterate` with fuel `s.I.card`. -/
noncomputable def terminal
    (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) :
    WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ :=
  iterate (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ s.I.card s

/-- With fuel at least `s.I.card`, `iterate` reaches a state on which `step` returns `none`. -/
lemma iterate_step_eq_none
    (k : ℕ)
    (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂)
    (hk : s.I.card ≤ k) :
    (iterate (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ k s).step
        (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ = none := by
  classical
  induction k generalizing s with
  | zero =>
      have hIempty : s.I = ∅ := by
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have : False := by
        rcases s.hI with ⟨x, hx⟩
        have hxI :
            x ∈ s.I :=
          (mem_inDegOneVerticesIn_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := s.I)).1 hx |>.1
        simp [hIempty] at hxI
      exact False.elim this
  | succ k ih =>
      simp [WFState.iterate]
      cases hstep :
          s.step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ with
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

/-- The terminal state is a stopping point of the recursion: `step` returns `none` on it. -/
lemma terminal_step_eq_none
    (s : WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂) :
    (s.terminal (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).step
        (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ = none := by
  classical
  -- `terminal s` is `iterate s.I.card s`.
  simpa [WFState.terminal] using
    iterate_step_eq_none (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ (k := s.I.card) s le_rfl

end WFState

/-! ### Wimmer terminal interval/permutation (API) -/

/-- The start state of the eligible-vertex recursion: the chosen component, together with an
in-degree-one vertex in it (from `chosenComponent_has_inDegOneVertex`). -/
noncomputable def startState (hBne : B₁ ≠ B₂) :
    WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ :=
  by
    classical
    -- Start from the chosen component containing an in-degree-one vertex.
    let y : Fin n :=
      Classical.choose
        (chosenComponent_has_inDegOneVertex (n := n)
          (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    have hy :
        y ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ ∧
          y ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne :=
      Classical.choose_spec
        (chosenComponent_has_inDegOneVertex (n := n)
          (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    have hyIn :
        y ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ := hy.1
    have hyC :
        y ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := hy.2
    refine ⟨chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne, ?_⟩
    refine ⟨y, ?_⟩
    exact (mem_inDegOneVerticesIn_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂
      (I := chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).2
      ⟨hyC, hyIn⟩

/-- The terminal state of the eligible-vertex recursion started at `startState`. -/
noncomputable def terminalState (hBne : B₁ ≠ B₂) :
    WFState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ :=
  (startState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).terminal
        (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂

/-! ### The interval recursion of the paper

It is built from `initialInterval` (the chosen component, made into a path), `neighborsIn` and
`maxVertex`, and the components `componentFinset` of the restricted graphs `restrictGraph`.
-/

/-- The start interval of the Wimmer–Friedgut recursion, `initialInterval`: the chosen
component, with its maximum vertex removed when the component is a cycle. -/
noncomputable def startIntervalWF (hBne : B₁ ≠ B₂) : Finset (Fin n) :=
  initialInterval (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

/-- The "next interval" selection at a nonempty interval `I`, following the Wimmer rule. -/
noncomputable def stepIntervalWF (I : Finset (Fin n)) (hI : I.Nonempty) : Finset (Fin n) :=
  by
    classical
    -- Max vertex and its neighbor set inside `I`.
    let M : Fin n :=
      maxVertex (n := n) (I := I) hI
    let I' : Finset (Fin n) := I.erase M
    let N : Finset (Fin n) :=
      neighborsIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I M
    by_cases hN : N.Nonempty
    · -- Use the component of `I'` containing the maximal neighbor. (This is the entire remainder
      -- in the endpoint case; in the split case it picks one side deterministically.)
      let u : Fin n := N.max' hN
      let J : Finset (Fin n) :=
        componentFinset (n := n)
          (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ I')
          u
      let N' : Finset (Fin n) := N.erase u
      by_cases hN' : N'.Nonempty
      · -- Two-neighbor split case: compare the two sides.
        let v : Fin n := N'.max' hN'
        let K : Finset (Fin n) :=
          componentFinset (n := n)
            (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ I')
            v
        -- Decide which side contains an in-degree-one vertex (if any), tie-breaking by maximum.
        let hasJ : Prop :=
          (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ (I := J)).Nonempty
        let hasK : Prop :=
          (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ (I := K)).Nonempty
        by_cases hJ : hasJ
        · by_cases hK : hasK
          · -- Both contain `inDegOne`: choose by larger maximum (if both are nonempty),
            -- otherwise pick the nonempty one.
            by_cases hJne : J.Nonempty
            · by_cases hKne : K.Nonempty
              · -- Compare maxima.
                let MJ : Fin n := J.max' hJne
                let MK : Fin n := K.max' hKne
                exact if MJ ≤ MK then K else J
              · exact J
            · exact K
          · exact J
        · by_cases hK : hasK
          · exact K
          · -- Neither side contains an in-degree-one vertex: choose by larger maximum when
            -- defined.
            by_cases hJne : J.Nonempty
            · by_cases hKne : K.Nonempty
              · let MJ : Fin n := J.max' hJne
                let MK : Fin n := K.max' hKne
                exact if MJ ≤ MK then K else J
              · exact J
            · exact K
      · -- One-neighbor endpoint case.
        exact J
    · -- No neighbor inside `I`: drop `M`.
      exact I'

/-- Fuel-bounded iteration of `stepIntervalWF`, stopping as soon as the interval has an even
number of vertices (an odd number of edges, for a path) or is empty. -/
noncomputable def iterateIntervalWF : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, I => I
  | Nat.succ k, I =>
      if Even I.card then
        I
      else if hI : I.Nonempty then
        iterateIntervalWF k (stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI)
      else
        I

/-- The Wimmer–Friedgut terminal interval: the result of iterating `stepIntervalWF` from
`startIntervalWF`, with fuel the size of the start interval, until the interval has an even
number of vertices. -/
noncomputable def terminalIntervalWF (hBne : B₁ ≠ B₂) : Finset (Fin n) :=
  let I₀ :=
    startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
  iterateIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ I₀.card I₀

/-- The reversal permutation of the terminal interval: `reverseOnSet` applied to
`terminalIntervalWF`. -/
noncomputable def terminalPermWF (hBne : B₁ ≠ B₂) : Equiv.Perm (Fin n) :=
  reverseOnSet (n := n)
    (terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)

end

end WimmerTerminal

end Slice
