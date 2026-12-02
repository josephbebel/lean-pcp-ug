import Slice.YoungBasis.Involution.Recursion
open Finset

namespace Slice

open BigOperators

/-!
# Interval states

The interval-selection recursion of the proof of Theorem 3.1 of Filmus, *Orthogonal basis for
functions over a slice of the Boolean hypercube* (following Wimmer and Friedgut), recast as an
`Option`-valued transition on states.

A state is a vertex finset `I` of the quadratic graph together with a witness that `I` contains
an `inDegOne` vertex. We define:
- `IntervalState`: an interval plus its `inDegOne` witness,
- `IntervalState.step`: one step of `intervalStep` (returning `none` when the recursion stops),
- `IntervalState.iterate`: a fuel-bounded iteration of `step`,
- `IntervalState.terminal`: the state reached after `I.card` iterations.

The lemmas here are the structural facts needed to define `step`: the chosen component lies in
`I` and still contains an `inDegOne` vertex. That `terminal` is a fixed point of the recursion
is `terminal_step_eq_none`, in `Slice.YoungBasis.Involution.Terminal.FixedPoint`.
-/

section Terminal

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-- A state of the interval-selection recursion: a vertex finset `I` together with a proof that
`I` contains a vertex of in-degree one in the quadratic graph. -/
structure IntervalState where
  I : Finset (Fin n)
  hI :
    (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ (I := I)).Nonempty

namespace IntervalState

/-- The connected component chosen inside `I` (the component of the maximal eligible vertex in
the graph restricted to `I`) again contains an `inDegOne` vertex. -/
lemma inDegOneVerticesIn_nonempty_chosenComponentIn
    (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I)).Nonempty) :
    (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂
          (I := chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ I hI)).Nonempty := by
  classical
  -- `chosenMaxVertexIn` is an eligible vertex, hence reachable from some `inDegOne` vertex.
  let M : Fin n :=
    chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I hI
  have hMmem :
      M ∈ eligibleVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I := by
    -- `max'` is a member (use the nonemptiness lemma for eligible vertices).
    have hne :
        (eligibleVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ I).Nonempty :=
      eligibleVerticesIn_nonempty_of_inDegOneVerticesIn_nonempty (n := n)
        (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ (I := I) hI
    simpa [M, chosenMaxVertexIn] using
      (Finset.max'_mem
        (eligibleVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I)
        hne)
  rcases (Finset.mem_filter.mp hMmem).2 with ⟨y, hyIn, hyReach⟩
  -- `y` lies in the chosen component, since it is reachable to `M` in the restricted graph.
  have hyComp :
      y ∈ chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI := by
    -- Membership in `componentFinset` is reachability from the base vertex.
    have hMy :
        (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ I).Reachable M y :=
      hyReach.symm
    simpa [chosenComponentIn, M, mem_componentFinset_iff] using hMy
  refine ⟨y, ?_⟩
  -- `y` is an `inDegOne` vertex and lies in the chosen component.
  exact (mem_inDegOneVerticesIn_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ (I := chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI)).2
    ⟨hyComp, (mem_inDegOneVerticesIn_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ (I := I)).1 hyIn |>.2⟩

lemma chosenMaxVertexIn_mem (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I)).Nonempty) :
    chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ∈ I := by
  classical
  -- `chosenMaxVertexIn` is the `max'` of `eligibleVerticesIn I`, hence it lies in that finset.
  have hne :
      (eligibleVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I).Nonempty :=
    eligibleVerticesIn_nonempty_of_inDegOneVerticesIn_nonempty (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ (I := I) hI
  have hmem :
      chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ∈
        eligibleVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I := by
    simpa [chosenMaxVertexIn] using
      (Finset.max'_mem
        (eligibleVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I)
        hne)
  exact (Finset.mem_filter.mp hmem).1

lemma mem_I_of_restrictGraph_walk {I : Finset (Fin n)} {u v : Fin n}
    (p : (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I).Walk u v)
    (hu : u ∈ I) :
    v ∈ I := by
  classical
  induction p with
  | nil =>
      simpa using hu
  | @cons u w v huw p ih =>
      have hwI : w ∈ I :=
        (adj_restrictGraph_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ (I := I) (x := u) (y := w)).1 huw |>.2.2
      exact ih hwI

/-- The component chosen inside `I` is a subset of `I`. -/
lemma chosenComponentIn_subset (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I)).Nonempty) :
    chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ⊆ I := by
  classical
  intro x hx
  have hxR :
      (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I).Reachable
        (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ I hI)
        x := by
    -- Unfold `chosenComponentIn` and rewrite membership in the component finset as reachability.
    have : x ∈ componentFinset (n := n)
        (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I)
        (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI) := by
      simpa [chosenComponentIn] using hx
    exact (mem_componentFinset_iff (n := n)
      (G := restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I)
      (v := chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI)
      (x := x)).1 this
  rcases hxR with ⟨p⟩
  have hstart :
      chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ∈ I :=
    chosenMaxVertexIn_mem (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I hI
  exact mem_I_of_restrictGraph_walk (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ (I := I) p hstart

/-- One step of the recursion on states: `none` if `intervalStep` stops (no `inDegOne` vertex
survives the removal of the maximal eligible vertex `M`), and otherwise the chosen component
`J` of `I.erase M`, with the witness that `J` contains an `inDegOne` vertex. -/
noncomputable def step (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
    (s : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂) :
    Option (IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂) :=
  by
    classical
    -- Avoid a dependent `match h : intervalStep ... with ...`; it makes rewriting painful.
    -- Instead, bind the value and match on it.
    let t :=
      intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI
    match ht : t with
    | none =>
        exact none
    | some J =>
        have h :
            intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI = some J := by
          -- `t` is definitionally the `intervalStep` value.
          simpa [t] using ht
        have hx :
            ∃ hI' :
              (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                    hcard₁ hcard₂
                    (I := s.I.erase
                      (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                        hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI))).Nonempty,
              J =
                chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂
                  (s.I.erase
                    (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                      hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI))
                  hI' :=
          (intervalStep_eq_some_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI (J := J)).1 h
        let hI' := Classical.choose hx
        have hJdef : J =
            chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂
              (s.I.erase
                (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI))
              hI' :=
          (Classical.choose_spec hx)
        have hJ' :
            (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂
                  (I := chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                    hcard₁ hcard₂ hdisj₁ hdisj₂
                    (s.I.erase
                      (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                        hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI))
                    hI')).Nonempty :=
          inDegOneVerticesIn_nonempty_chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂)
            (B₂ := B₂) hcard₁ hcard₂ hdisj₁ hdisj₂
            (I := s.I.erase
              (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ s.I s.hI))
            hI'
        exact some ⟨J, by simpa [hJdef] using hJ'⟩

/-- `iterate k s` applies `step` up to `k` times, stopping at the first state where `step`
returns `none`. -/
noncomputable def iterate (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂) :
    ℕ →
      IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ →
        IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂
  | 0, s => s
  | Nat.succ k, s =>
      match step (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ s
      with
      | none => s
      | some s' => iterate hdisj₁ hdisj₂ k s'

/-- The terminal state of the recursion started at `s`: the result of `s.I.card` iterations of
`step`. Each step removes at least one vertex, so this many iterations reach a state on which
`step` returns `none`. -/
noncomputable def terminal (s : IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂) :
    IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ :=
  iterate (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ s.I.card s

end IntervalState

end Terminal

end Slice
