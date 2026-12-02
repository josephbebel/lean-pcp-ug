import Slice.YoungBasis.Involution.Wimmer.Recursion
open Finset

namespace Slice

open BigOperators

/-!
# Properties of the Wimmer–Friedgut recursion

Combinatorial properties of the Wimmer–Friedgut terminal-interval recursion of
`Slice.YoungBasis.Involution.Wimmer.Recursion`:

* the start interval `startIntervalWF` is nonempty (`startIntervalWF_nonempty`), and if it has an
  even number of vertices it is already the terminal interval;
* a step `stepIntervalWF` returns a subset of the interval with its maximum vertex removed, so
  it strictly decreases the cardinality (`card_stepIntervalWF_lt`);
* the terminal interval is contained in the start interval
  (`terminalIntervalWF_subset_startIntervalWF`) and has an even number of vertices
  (`terminalIntervalWF_card_even`).
-/

namespace WimmerTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-! ### Reachability inside `restrictGraph` -/

lemma reachable_restrictGraph_mem {I : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ I)
    (h : (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I).Reachable u v) :
    v ∈ I := by
  classical
  rcases h with ⟨p⟩
  -- A walk in `restrictGraph I` can only visit vertices in `I` since all edges are internal.
  induction p with
  | nil =>
      simpa using hu
  | @cons x y z hxy p ih =>
      have hy : y ∈ I :=
        (adj_restrictGraph_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          (hcard₁ := hcard₁) (hcard₂ := hcard₂) (hdisj₁ := hdisj₁) (hdisj₂ := hdisj₂)
          (I := I) (x := x) (y := y)).1 hxy |>.2.2
      exact ih hy

lemma componentFinset_restrictGraph_subset (I : Finset (Fin n)) (u : Fin n) (hu : u ∈ I) :
    componentFinset (n := n)
        (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I) u ⊆ I := by
  classical
  intro v hv
  have hreach :
      (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I).Reachable u v :=
    (mem_componentFinset_iff (n := n) (G :=
        restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I) (v := u) (x := v)).1 hv
  exact reachable_restrictGraph_mem (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hu hreach

/-! ### Nonemptiness of the start interval -/

/-- The start interval of the Wimmer–Friedgut recursion is nonempty. -/
lemma startIntervalWF_nonempty (hBne : B₁ ≠ B₂) :
    (startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).Nonempty := by
  classical
  -- Unfold `startIntervalWF` to `initialInterval` and split on the cycle predicate.
  dsimp [startIntervalWF, initialInterval]
  by_cases hcyc :
      isCycleComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
  · -- Cycle case: `initialInterval = chosenComponent.erase chosenMaxVertex`, and the cycle property
    -- gives a neighbor of `chosenMaxVertex` still inside the component.
    have hxC :
        chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ∈
          chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne :=
      chosenMaxVertex_mem_chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
    have hdeg :
        (neighborsFinset (n := n)
            (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂)
            (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).Nonempty := by
      have hcard2 := hcyc _ hxC
      -- `card = 2` implies nonempty.
      exact Finset.card_pos.mp (by simp [hcard2])
    -- Pick a neighbor `y`.
    refine ⟨(neighborsFinset (n := n)
        (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂)
        (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).max' hdeg, ?_⟩
    have hyN :
        (neighborsFinset (n := n)
            (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂)
            (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).max' hdeg ∈
          neighborsFinset (n := n)
            (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂)
            (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) :=
      Finset.max'_mem _ hdeg
    have hyAdj :
        (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂).Adj
          (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
          ((neighborsFinset (n := n)
              (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂)
              (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).max' hdeg) := by
      exact (mem_neighborsFinset_iff (n := n)
        (G := quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂)
        (x := chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
        (y := (neighborsFinset (n := n)
          (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂)
          (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).max' hdeg)).1 hyN
    have hyC :
        (neighborsFinset (n := n)
              (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂)
              (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).max' hdeg ∈
          chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne :=
      mem_chosenComponent_of_adj (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne hxC hyAdj
    have hyNe :
        (neighborsFinset (n := n)
              (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂)
              (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).max' hdeg ≠
            chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ hBne :=
      (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂).ne_of_adj
        ((quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂).adj_symm hyAdj)
    simp [hcyc, Finset.mem_erase, hyC, hyNe]
  · -- Non-cycle case: `initialInterval = chosenComponent`, which is nonempty by construction.
    have hxC :
        chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ∈
          chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne :=
      chosenMaxVertex_mem_chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
    exact ⟨_, by simpa [hcyc] using hxC⟩

/-- If the start interval has an even number of vertices, the recursion stops at once: the
terminal interval equals the start interval. -/
lemma terminalIntervalWF_eq_startIntervalWF_of_even_start
    (hBne : B₁ ≠ B₂)
    (hEven :
      Even
        (startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).card) :
    terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne =
      startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  -- `iterateIntervalWF` stops immediately on an even-card interval once we unfold one step of
  -- the recursion on the fuel.
  set I₀ :=
    startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
  by_cases h0 : I₀.card = 0
  · have : I₀ = ∅ := Finset.card_eq_zero.mp h0
    simp [terminalIntervalWF, I₀, this, iterateIntervalWF]
  · rcases Nat.exists_eq_succ_of_ne_zero h0 with ⟨k, hk⟩
    have hEven' : Even (Nat.succ k) := by
      simpa [I₀, hk] using hEven
    simp [terminalIntervalWF, I₀, hk, iterateIntervalWF, hEven']

lemma terminalIntervalWF_nonempty_of_even_start
    (hBne : B₁ ≠ B₂)
    (hEven :
      Even
        (startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).card) :
    (terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).Nonempty := by
  classical
  simpa [terminalIntervalWF_eq_startIntervalWF_of_even_start (n := n) (A₁ := A₁) (B₁ := B₁)
    (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hdisj₁ hdisj₂ hBne hEven] using
    startIntervalWF_nonempty (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

/-! ### `stepIntervalWF` shrinks the interval -/

/-- A step of the recursion returns a subset of `I` with its maximum vertex removed. -/
lemma stepIntervalWF_subset_erase_maxVertex (I : Finset (Fin n)) (hI : I.Nonempty) :
    stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ⊆
      I.erase (maxVertex (n := n) (I := I) hI) := by
  classical
  let M : Fin n := maxVertex (n := n) (I := I) hI
  let I' : Finset (Fin n) := I.erase M
  let N : Finset (Fin n) :=
    neighborsIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I M
  -- The result always lies in `I'` (hence in `I.erase M`).
  change
      (stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI) ⊆ I'
  -- Follow the `by_cases` tree, but each branch returns either `I'` or a component inside `I'`.
  by_cases hN : N.Nonempty
  · -- Neighbor case: all branches pick either `J` or `K`, both subsets of `I'`.
    let u : Fin n := N.max' hN
    have huN : u ∈ N := Finset.max'_mem N hN
    have huI : u ∈ I := neighborsIn_subset (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I M huN
    have huAdj :
        (quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂).Adj M u := by
      have : u ∈ neighborsFinset (n := n)
          (quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂) M :=
        (Finset.mem_inter.mp huN).1
      exact (mem_neighborsFinset_iff (n := n) (G :=
        quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂) (x := M) (y := u)).1 this
    have huNe : u ≠ M :=
      ((quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂).ne_of_adj huAdj).symm
    have huI' : u ∈ I' := by
      simp [I', M, Finset.mem_erase, huI, huNe]
    let J : Finset (Fin n) :=
      componentFinset (n := n)
        (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ I')
        u
    have hJsub : J ⊆ I' :=
      componentFinset_restrictGraph_subset (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I' u huI'
    let N' : Finset (Fin n) := N.erase u
    by_cases hN' : N'.Nonempty
    · let v : Fin n := N'.max' hN'
      have hvN' : v ∈ N' := Finset.max'_mem N' hN'
      have hvN : v ∈ N := (Finset.mem_erase.mp hvN').2
      have hvI : v ∈ I :=
        neighborsIn_subset (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I M hvN
      have hvAdj :
          (quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂).Adj M v := by
        have : v ∈ neighborsFinset (n := n)
            (quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂) M :=
          (Finset.mem_inter.mp hvN).1
        exact (mem_neighborsFinset_iff (n := n) (G :=
          quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂) (x := M) (y := v)).1 this
      have hvNe : v ≠ M :=
        ((quadGraphWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂).ne_of_adj hvAdj).symm
      have hvI' : v ∈ I' := by
        simp [I', M, Finset.mem_erase, hvI, hvNe]
      let K : Finset (Fin n) :=
        componentFinset (n := n)
          (restrictGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ I')
          v
      have hKsub : K ⊆ I' :=
        componentFinset_restrictGraph_subset (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I' v hvI'
      -- Both `J` and `K` are subsets of `I'`, so any nested `if` picking one of them is too.
      have hIfJK : ∀ {p : Prop} [Decidable p], (if p then K else J) ⊆ I' := by
        intro p _ x hx
        by_cases hp : p
        · have hxK : x ∈ K := by simpa [hp] using hx
          exact hKsub hxK
        · have hxJ : x ∈ J := by simpa [hp] using hx
          exact hJsub hxJ
      -- Split on the conditions used in the definition of `stepIntervalWF`.
      by_cases hHasJ :
          (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ (I := J)).Nonempty
      · by_cases hHasK :
            (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ (I := K)).Nonempty
        · -- Both `hasJ` and `hasK`.
          by_cases hJne : J.Nonempty
          · by_cases hKne : K.Nonempty
            · -- Both nonempty: choose by max comparison.
              have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                    hcard₁ hcard₂ hdisj₁ hdisj₂ I hI =
                  if J.max' hJne ≤ K.max' hKne then K else J := by
                simp [stepIntervalWF, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne, hKne]
              -- Subset holds regardless of which side is picked.
              intro x hx
              have hxR :
                  x ∈ (if J.max' hJne ≤ K.max' hKne then K else J) := by
                simpa [this] using hx
              exact hIfJK (p := (J.max' hJne ≤ K.max' hKne)) hxR
            · -- `K` empty: definition returns `J`.
              have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                    hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = J := by
                simp [stepIntervalWF, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne, hKne]
              simpa [this] using hJsub
          · -- `J` empty: definition returns `K`.
            have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = K := by
              simp [stepIntervalWF, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne]
            simpa [this] using hKsub
        · -- Only `hasJ`: definition returns `J`.
          have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = J := by
            simp [stepIntervalWF, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK]
          simpa [this] using hJsub
      · by_cases hHasK :
            (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ (I := K)).Nonempty
        · -- Only `hasK`: definition returns `K`.
          have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = K := by
            simp [stepIntervalWF, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK]
          simpa [this] using hKsub
        · -- Neither has an in-degree-one vertex: tie-break by max when possible.
          by_cases hJne : J.Nonempty
          · by_cases hKne : K.Nonempty
            · have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                    hcard₁ hcard₂ hdisj₁ hdisj₂ I hI =
                  if J.max' hJne ≤ K.max' hKne then K else J := by
                simp [stepIntervalWF, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne, hKne]
              intro x hx
              have hxR :
                  x ∈ (if J.max' hJne ≤ K.max' hKne then K else J) := by
                simpa [this] using hx
              exact hIfJK (p := (J.max' hJne ≤ K.max' hKne)) hxR
            · have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                    hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = J := by
                simp [stepIntervalWF, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne, hKne]
              simpa [this] using hJsub
          · have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = K := by
              simp [stepIntervalWF, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne]
            simpa [this] using hKsub
    · -- One-neighbor case: `stepIntervalWF` returns `J`.
      have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = J := by
        simp [stepIntervalWF, M, I', N, hN, u, J, N', hN']
      simpa [this] using hJsub
  · -- No-neighbor case: `stepIntervalWF` is `I.erase M`.
    have : stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = I' := by
      simp [stepIntervalWF, M, I', N, hN]
    simp [this]

lemma card_stepIntervalWF_le_pred (I : Finset (Fin n)) (hI : I.Nonempty) :
    (stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI).card ≤ Nat.pred I.card := by
  classical
  have hsubset :
      stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ⊆
        I.erase (maxVertex (n := n) (I := I) hI) :=
    stepIntervalWF_subset_erase_maxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂)
      (B₂ := B₂) hcard₁ hcard₂ hdisj₁ hdisj₂ I hI
  have hMmem : maxVertex (n := n) (I := I) hI ∈ I :=
    maxVertex_mem (n := n) (I := I) hI
  have hcardErase : (I.erase (maxVertex (n := n) (I := I) hI)).card = Nat.pred I.card := by
    simpa [Nat.pred_eq_sub_one] using (Finset.card_erase_of_mem hMmem)
  have hle : (stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI).card ≤
      (I.erase (maxVertex (n := n) (I := I) hI)).card :=
    Finset.card_le_card hsubset
  simpa [hcardErase] using hle

/-- A step of the recursion strictly decreases the number of vertices. -/
lemma card_stepIntervalWF_lt (I : Finset (Fin n)) (hI : I.Nonempty) :
    (stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI).card < I.card := by
  classical
  have hle :
      (stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI).card ≤ Nat.pred I.card :=
    card_stepIntervalWF_le_pred (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I hI
  have hpos : 0 < I.card := Finset.card_pos.2 hI
  exact lt_of_le_of_lt hle (Nat.pred_lt (Nat.ne_of_gt hpos))

lemma stepIntervalWF_subset (I : Finset (Fin n)) (hI : I.Nonempty) :
    stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ⊆ I := by
  classical
  refine (stepIntervalWF_subset_erase_maxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I hI) |>.trans ?_
  exact Finset.erase_subset _ _

lemma iterateIntervalWF_subset :
    ∀ fuel (I : Finset (Fin n)),
      iterateIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ fuel I ⊆ I
  | 0, I => by
      simp [iterateIntervalWF]
  | Nat.succ fuel, I => by
      classical
      by_cases hEven : Even I.card
      · simp [iterateIntervalWF, hEven]
      · by_cases hI : I.Nonempty
        · have hstep :
              iterateIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂ fuel
                  (stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                    hcard₁ hcard₂ hdisj₁ hdisj₂ I hI) ⊆
                stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂ I hI :=
            iterateIntervalWF_subset fuel _
          have hstep' :
              stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ⊆ I :=
            stepIntervalWF_subset (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ I hI
          simpa [iterateIntervalWF, hEven, dite_eq_left hI] using hstep.trans hstep'
        · -- `I` is empty, so the definition returns `I`.
          simp [iterateIntervalWF, hEven, dite_eq_right hI]

/-- The terminal interval is contained in the start interval. -/
lemma terminalIntervalWF_subset_startIntervalWF (hBne : B₁ ≠ B₂) :
    terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ⊆
      startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  simp [terminalIntervalWF]
  exact iterateIntervalWF_subset (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ _ _

/-! ### `iterateIntervalWF` always reaches an even-card interval (with enough fuel) -/

/-- With fuel at least `I.card`, the iteration from `I` ends at an interval with an even number of
vertices. -/
lemma iterateIntervalWF_even_of_card_le_fuel :
    ∀ fuel (I : Finset (Fin n)), I.card ≤ fuel →
      Even
        (iterateIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ fuel I).card
  | 0, I, hle => by
      have hcard : I.card = 0 := Nat.eq_zero_of_le_zero hle
      have hI : I = ∅ := Finset.card_eq_zero.mp hcard
      simp [iterateIntervalWF, hI]
  | Nat.succ fuel, I, hle => by
      classical
      by_cases hEven : Even I.card
      · simp [iterateIntervalWF, hEven]
      · -- Odd-card case: we take a step (unless `I` is empty, which cannot happen here).
        have hIne : I.Nonempty := by
          have : I.card ≠ 0 := by
            intro h0
            have : Even I.card := by
              simp [h0]
            exact hEven this
          have hpos : 0 < I.card := Nat.pos_of_ne_zero this
          exact Finset.card_pos.mp hpos
        have hpred_le : Nat.pred I.card ≤ fuel := by
          -- `pred` is monotone and `pred (fuel+1) = fuel`.
          simpa using (Nat.pred_le_pred hle)
        have hstep_le : (stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ I hIne).card ≤ fuel := by
          exact le_trans
            (card_stepIntervalWF_le_pred (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ I hIne)
            hpred_le
        -- Recurse on remaining fuel.
        simpa [iterateIntervalWF, hEven, dite_eq_left hIne] using
          iterateIntervalWF_even_of_card_le_fuel (fuel := fuel)
            (I := stepIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ I hIne)
            hstep_le

/-- The Wimmer–Friedgut terminal interval has an even number of vertices. -/
lemma terminalIntervalWF_card_even (hBne : B₁ ≠ B₂) :
    Even
      (terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).card := by
  classical
  -- `terminalIntervalWF` runs `iterateIntervalWF` with `fuel = I₀.card` on `I₀`.
  let I₀ :=
    startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne
  have h :
      Even
        (iterateIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂ I₀.card I₀).card :=
    iterateIntervalWF_even_of_card_le_fuel (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ (fuel := I₀.card) (I := I₀) le_rfl
  simpa [terminalIntervalWF, I₀] using h

end

end WimmerTerminal

end Slice
