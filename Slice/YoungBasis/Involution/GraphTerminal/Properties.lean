import Slice.YoungBasis.Involution.GraphTerminal.Recursion
open Finset

namespace Slice

open BigOperators

/-!
# Properties of the terminal-interval recursion on labelled edge sets

Structural properties of the recursion of `Slice.YoungBasis.Involution.GraphTerminal.Recursion`:
the initial interval is nonempty; `stepInterval` maps `I` into `I` minus its maximum, so it strictly
shrinks the interval; the terminal interval has even cardinality (`terminalInterval_card_even`)
and is contained in the initial interval (`terminalInterval_subset_initialInterval`). These are the
analogues, for the edge-set recursion, of `Slice.YoungBasis.Involution.Wimmer.Properties`.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Reachability inside `restrictGraph` -/

omit [DecidableEq (Fin n)] in
lemma reachable_restrictGraph_mem {E : Finset (LabeledEdge n)} {I : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ I)
    (h : (restrictGraph (n := n) E I).Reachable u v) :
    v ∈ I := by
  classical
  rcases h with ⟨p⟩
  induction p with
  | nil =>
      simpa using hu
  | @cons x y z hxy p ih =>
      have hy : y ∈ I :=
        (adj_restrictGraph_iff (n := n) (E := E) (I := I) (x := x) (y := y)).1 hxy |>.2.2
      exact ih hy

lemma componentFinset_restrictGraph_subset (E : Finset (LabeledEdge n)) (I : Finset (Fin n))
    (u : Fin n) (hu : u ∈ I) :
    componentFinset (n := n) (restrictGraph (n := n) E I) u ⊆ I := by
  classical
  intro v hv
  have hreach : (restrictGraph (n := n) E I).Reachable u v :=
    (mem_componentFinset_iff (n := n) (G := restrictGraph (n := n) E I) (v := u) (x := v)).1 hv
  exact reachable_restrictGraph_mem (n := n) (E := E) (I := I) hu hreach

/-! ### Nonemptiness of the initial interval -/

lemma initialInterval_nonempty (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    (initialInterval (n := n) E hE).Nonempty := by
  classical
  dsimp [initialInterval]
  by_cases hcyc : isCycleComponent (n := n) E hE
  · -- Cycle case: the chosen max vertex has two neighbors in the component, hence a neighbor remains
    -- after erasing it.
    have hxC :
        chosenMaxVertex (n := n) E hE ∈ chosenComponent (n := n) E hE :=
      chosenMaxVertex_mem_chosenComponent (n := n) (E := E) hE
    have hdeg :
        (neighborsFinset (n := n) (quadGraph (n := n) E)
            (chosenMaxVertex (n := n) E hE)).Nonempty := by
      have hcard2 := hcyc _ hxC
      exact Finset.card_pos.mp (by simp [hcard2])
    let y : Fin n :=
      (neighborsFinset (n := n) (quadGraph (n := n) E)
          (chosenMaxVertex (n := n) E hE)).max' hdeg
    have hyN :
        y ∈ neighborsFinset (n := n) (quadGraph (n := n) E)
          (chosenMaxVertex (n := n) E hE) :=
      Finset.max'_mem _ hdeg
    have hyAdj :
        (quadGraph (n := n) E).Adj (chosenMaxVertex (n := n) E hE) y := by
      exact (mem_neighborsFinset_iff (n := n) (G := quadGraph (n := n) E)
        (x := chosenMaxVertex (n := n) E hE) (y := y)).1 hyN
    have hyC : y ∈ chosenComponent (n := n) E hE := by
      -- Reachability by a one-edge walk.
      have : (quadGraph (n := n) E).Reachable (chosenMaxVertex (n := n) E hE) y :=
        ⟨SimpleGraph.Walk.cons hyAdj SimpleGraph.Walk.nil⟩
      exact (mem_componentFinset_iff (n := n) (G := quadGraph (n := n) E)
        (v := chosenMaxVertex (n := n) E hE) (x := y)).2 this
    have hyNe : y ≠ chosenMaxVertex (n := n) E hE :=
      ((quadGraph (n := n) E).ne_of_adj hyAdj).symm
    refine ⟨y, ?_⟩
    simp [hcyc, hyC, hyNe]
  · -- Non-cycle: `initialInterval` is the chosen component, which is nonempty.
    exact ⟨chosenMaxVertex (n := n) E hE, by simpa [hcyc] using chosenMaxVertex_mem_chosenComponent (n := n) (E := E) hE⟩

/-! ### If the initial interval is already even-card, the recursion stops immediately -/

lemma terminalInterval_eq_initialInterval_of_even_initial
    (E : Finset (LabeledEdge n)) (hE : (inDegOneVertices (n := n) E).Nonempty)
    (hEven : Even (initialInterval (n := n) E hE).card) :
    terminalInterval (n := n) E hE = initialInterval (n := n) E hE := by
  classical
  -- `iterateInterval` stops immediately on an even-card interval once we unfold one step of the
  -- recursion on the fuel.
  set I₀ := initialInterval (n := n) E hE
  by_cases h0 : I₀.card = 0
  · have : I₀ = ∅ := Finset.card_eq_zero.mp h0
    simp [terminalInterval, I₀, this, iterateInterval]
  · rcases Nat.exists_eq_succ_of_ne_zero h0 with ⟨k, hk⟩
    have hEven' : Even (Nat.succ k) := by
      simpa [I₀, hk] using hEven
    simp [terminalInterval, I₀, hk, iterateInterval, hEven']

lemma terminalInterval_nonempty_of_even_initial
    (E : Finset (LabeledEdge n)) (hE : (inDegOneVertices (n := n) E).Nonempty)
    (hEven : Even (initialInterval (n := n) E hE).card) :
    (terminalInterval (n := n) E hE).Nonempty := by
  classical
  simpa [terminalInterval_eq_initialInterval_of_even_initial (n := n) (E := E) hE hEven] using
    initialInterval_nonempty (n := n) (E := E) hE

/-! ### `stepInterval` shrinks the interval -/

lemma stepInterval_subset_erase_maxVertex (E : Finset (LabeledEdge n))
    (I : Finset (Fin n)) (hI : I.Nonempty) :
    stepInterval (n := n) E I hI ⊆ I.erase (maxVertex (n := n) (I := I) hI) := by
  classical
  -- Follow the case split in the definition of `stepInterval`; every case stays in
  -- `I.erase M`.
  let M : Fin n := maxVertex (n := n) (I := I) hI
  let I' : Finset (Fin n) := I.erase M
  let N : Finset (Fin n) := neighborsIn (n := n) E I M
  change stepInterval (n := n) E I hI ⊆ I'
  by_cases hN : N.Nonempty
  · let u : Fin n := N.max' hN
    have huN : u ∈ N := Finset.max'_mem N hN
    have huI : u ∈ I := neighborsIn_subset (n := n) (E := E) (I := I) (x := M) huN
    have huNe : u ≠ M := by
      -- membership in `neighborsFinset` implies adjacency, hence inequality.
      have : u ∈ neighborsFinset (n := n) (quadGraph (n := n) E) M := (Finset.mem_inter.mp huN).1
      have huAdj : (quadGraph (n := n) E).Adj M u :=
        (mem_neighborsFinset_iff (n := n) (G := quadGraph (n := n) E) (x := M) (y := u)).1 this
      exact (quadGraph (n := n) E).ne_of_adj huAdj |>.symm
    have huI' : u ∈ I' := by
      simp [I', Finset.mem_erase, huI, huNe]
    let J : Finset (Fin n) := componentFinset (n := n) (restrictGraph (n := n) E I') u
    have hJsub : J ⊆ I' :=
      componentFinset_restrictGraph_subset (n := n) (E := E) (I := I') u huI'
    let N' : Finset (Fin n) := N.erase u
    by_cases hN' : N'.Nonempty
    · let v : Fin n := N'.max' hN'
      have hvN' : v ∈ N' := Finset.max'_mem N' hN'
      have hvN : v ∈ N := (Finset.mem_erase.mp hvN').2
      have hvI : v ∈ I := neighborsIn_subset (n := n) (E := E) (I := I) (x := M) hvN
      have hvNe : v ≠ M := by
        have : v ∈ neighborsFinset (n := n) (quadGraph (n := n) E) M := (Finset.mem_inter.mp hvN).1
        have hvAdj : (quadGraph (n := n) E).Adj M v :=
          (mem_neighborsFinset_iff (n := n) (G := quadGraph (n := n) E) (x := M) (y := v)).1 this
        exact (quadGraph (n := n) E).ne_of_adj hvAdj |>.symm
      have hvI' : v ∈ I' := by
        simp [I', Finset.mem_erase, hvI, hvNe]
      let K : Finset (Fin n) := componentFinset (n := n) (restrictGraph (n := n) E I') v
      have hKsub : K ⊆ I' :=
        componentFinset_restrictGraph_subset (n := n) (E := E) (I := I') v hvI'
      have hIfJK : ∀ {p : Prop} [Decidable p], (if p then K else J) ⊆ I' := by
        intro p _ x hx
        by_cases hp : p
        · have hxK : x ∈ K := by simpa [hp] using hx
          exact hKsub hxK
        · have hxJ : x ∈ J := by simpa [hp] using hx
          exact hJsub hxJ
      -- The definition's case split returns either `J` or `K`.
      by_cases hHasJ : (inDegOneVerticesIn (n := n) E J).Nonempty
      · by_cases hHasK : (inDegOneVerticesIn (n := n) E K).Nonempty
        · by_cases hJne : J.Nonempty
          · by_cases hKne : K.Nonempty
            · have hdef :
                  stepInterval (n := n) E I hI =
                    if J.max' hJne ≤ K.max' hKne then K else J := by
                simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne, hKne]
              intro x hx
              have hxR : x ∈ (if J.max' hJne ≤ K.max' hKne then K else J) := by
                simpa [hdef] using hx
              exact hIfJK (p := (J.max' hJne ≤ K.max' hKne)) hxR
            · have hdef : stepInterval (n := n) E I hI = J := by
                simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne, hKne]
              simpa [hdef] using hJsub
          · have hdef : stepInterval (n := n) E I hI = K := by
              simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne]
            simpa [hdef] using hKsub
        · have hdef : stepInterval (n := n) E I hI = J := by
            simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK]
          simpa [hdef] using hJsub
      · by_cases hHasK : (inDegOneVerticesIn (n := n) E K).Nonempty
        · have hdef : stepInterval (n := n) E I hI = K := by
            simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK]
          simpa [hdef] using hKsub
        · by_cases hJne : J.Nonempty
          · by_cases hKne : K.Nonempty
            · have hdef :
                  stepInterval (n := n) E I hI =
                    if J.max' hJne ≤ K.max' hKne then K else J := by
                simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne, hKne]
              intro x hx
              have hxR : x ∈ (if J.max' hJne ≤ K.max' hKne then K else J) := by
                simpa [hdef] using hx
              exact hIfJK (p := (J.max' hJne ≤ K.max' hKne)) hxR
            · have hdef : stepInterval (n := n) E I hI = J := by
                simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne, hKne]
              simpa [hdef] using hJsub
          · have hdef : stepInterval (n := n) E I hI = K := by
              simp [stepInterval, M, I', N, hN, u, J, N', hN', v, K, hHasJ, hHasK, hJne]
            simpa [hdef] using hKsub
    · have hdef : stepInterval (n := n) E I hI = J := by
        simp [stepInterval, M, I', N, hN, u, J, N', hN']
      simpa [hdef] using hJsub
  · have hdef : stepInterval (n := n) E I hI = I' := by
      simp [stepInterval, M, I', N, hN]
    simp [hdef]

lemma card_stepInterval_le_pred (E : Finset (LabeledEdge n))
    (I : Finset (Fin n)) (hI : I.Nonempty) :
    (stepInterval (n := n) E I hI).card ≤ Nat.pred I.card := by
  classical
  have hsubset :
      stepInterval (n := n) E I hI ⊆ I.erase (maxVertex (n := n) (I := I) hI) :=
    stepInterval_subset_erase_maxVertex (n := n) (E := E) (I := I) hI
  have hMmem : maxVertex (n := n) (I := I) hI ∈ I := Finset.max'_mem I hI
  have hcardErase : (I.erase (maxVertex (n := n) (I := I) hI)).card = Nat.pred I.card := by
    simpa [Nat.pred_eq_sub_one] using (Finset.card_erase_of_mem hMmem)
  have hle : (stepInterval (n := n) E I hI).card ≤ (I.erase (maxVertex (n := n) (I := I) hI)).card :=
    Finset.card_le_card hsubset
  simpa [hcardErase] using hle

lemma iterateInterval_even_of_card_le_fuel (E : Finset (LabeledEdge n)) :
    ∀ fuel (I : Finset (Fin n)), I.card ≤ fuel →
      Even (iterateInterval (n := n) E fuel I).card
  | 0, I, hle => by
      have hcard : I.card = 0 := Nat.eq_zero_of_le_zero hle
      have hI : I = ∅ := Finset.card_eq_zero.mp hcard
      simp [iterateInterval, hI]
  | Nat.succ fuel, I, hle => by
      classical
      by_cases hEven : Even I.card
      · simp [iterateInterval, hEven]
      · have hIne : I.Nonempty := by
          have : I.card ≠ 0 := by
            intro h0
            have : Even I.card := by simp [h0]
            exact hEven this
          have hpos : 0 < I.card := Nat.pos_of_ne_zero this
          exact Finset.card_pos.mp hpos
        have hpred_le : Nat.pred I.card ≤ fuel := by
          simpa using (Nat.pred_le_pred hle)
        have hstep_le : (stepInterval (n := n) E I hIne).card ≤ fuel := by
          exact le_trans (card_stepInterval_le_pred (n := n) (E := E) (I := I) hIne) hpred_le
        simpa [iterateInterval, hEven, dite_eq_left hIne] using
          iterateInterval_even_of_card_le_fuel (E := E) (fuel := fuel)
            (I := stepInterval (n := n) E I hIne) hstep_le

/-- The terminal interval has even cardinality. -/
lemma terminalInterval_card_even (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    Even (terminalInterval (n := n) E hE).card := by
  classical
  -- `terminalInterval` runs `iterateInterval` with fuel `I₀.card` on `I₀`.
  let I₀ := initialInterval (n := n) E hE
  have := iterateInterval_even_of_card_le_fuel (n := n) (E := E) I₀.card I₀ le_rfl
  simpa [terminalInterval, I₀] using this

/-! ### The recursion stays inside the starting interval -/

lemma iterateInterval_subset (E : Finset (LabeledEdge n)) :
    ∀ fuel (I : Finset (Fin n)), iterateInterval (n := n) E fuel I ⊆ I
  | 0, I => by
      simp [iterateInterval]
  | Nat.succ fuel, I => by
      classical
      by_cases hEven : Even I.card
      · simp [iterateInterval, hEven]
      · by_cases hI : I.Nonempty
        · -- `stepInterval ⊆ I.erase M ⊆ I`, then the induction hypothesis
          have hsubStep :
              stepInterval (n := n) E I hI ⊆ I := by
            intro x hx
            have hx' :
                x ∈ I.erase (maxVertex (n := n) (I := I) hI) :=
              stepInterval_subset_erase_maxVertex (n := n) (E := E) (I := I) hI hx
            exact (Finset.mem_erase.mp hx').2
          have hsub :
              iterateInterval (n := n) E fuel (stepInterval (n := n) E I hI) ⊆
                stepInterval (n := n) E I hI :=
            iterateInterval_subset (E := E) (fuel := fuel) (I := stepInterval (n := n) E I hI)
          intro x hx
          have hx0 :
              x ∈ iterateInterval (n := n) E fuel (stepInterval (n := n) E I hI) := by
            simpa [iterateInterval, hEven, dite_eq_left hI] using hx
          have hx1 : x ∈ stepInterval (n := n) E I hI := hsub hx0
          exact hsubStep hx1
        · simp [iterateInterval, hEven, dite_eq_right hI]

/-- The terminal interval is contained in the initial interval. -/
lemma terminalInterval_subset_initialInterval
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    terminalInterval (n := n) E hE ⊆ initialInterval (n := n) E hE := by
  classical
  -- `terminalInterval` is `iterateInterval` on `I₀`, and `iterateInterval` stays inside `I₀`.
  let I₀ := initialInterval (n := n) E hE
  have := iterateInterval_subset (n := n) (E := E) I₀.card I₀
  simpa [terminalInterval, I₀] using this

end

end GraphTerminal

end Slice
