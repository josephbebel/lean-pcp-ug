import PCP.BenSassonSudan.Routing.Benes
import PCP.BenSassonSudan.Coloring.CSP
import PCP.BenSassonSudan.Theorem9.CnfLayout
import PCP.BenSassonSudan.Theorem9.OmegaCircuit
import PCP.BenSassonSudan.Routing.TabulatedCorrect

/-!
# Step 1 of Theorem 9: embedding a CNF in the wrapped de Bruijn graph

This file proves the combinatorial half of Theorem 9 of Ben-Sasson–Sudan (*Simple PCPs with
Poly-log Rate and Query Complexity*): a CNF becomes a local three-color constraint system on the
wrapped de Bruijn graph whose legal colorings are exactly the satisfying assignments.

The construction has two independent halves.

* **The graph half.**  `exists_layerZeroCircuitRule` turns the
  simultaneous routing lemma `exists_wrappedRouting` into a *circuit* on layer
  zero of the wrapped graph.  The local rule at a vertex off layer
  zero is a *copy* along the branch the routed packet through it takes, and the
  local rule at a layer-zero vertex `(w, 0)` is an arbitrary predicate of the
  three bits
  `color (w, 0)`, `color (σ w, 0)`, `color (σ (toggleLast w), 0)`.
  Vertex disjointness makes the copy rules well defined (each vertex carries
  exactly one packet) and the copy chains transport the value at the end of a
  routed path back to its start, which is what makes the layer-zero rule read
  the two values above.  `toggleLast w` appears because the two de Bruijn
  successors of `(w, 0)` are also the two successors of `(toggleLast w, 0)`, so
  the packets `w` and `toggleLast w` are exactly the two packets whose values
  the rule at `(w, 0)` can see.

  This layer-zero form does not suffice for a CNF, and the docstring of
  `exists_layerZeroCircuitRule` sketches why: collapsing everything onto layer zero leaves a
  disjoint union of *cycles* of two-in two-out gates, whose cuts carry two
  bits, so only functions computable by a four-state nondeterministic
  read-once automaton survive; threshold CNFs already fail.  A CNF layout has
  to use the depth of the network, which is what the hypothesis `5 * k < m` provides.

* **The full-depth layout.** `exists_layeredRule` unpacks a coloring into
  a cyclically closed omega network of depth `m` and width `2 ^ k`.
  `exists_omegaCircuit_of_cnf` supplies a circuit of at most `5 * k` columns
  under `cnfLayoutBound φ ≤ 2 ^ k`, using fanout, permutation routing, and
  a tree pass. `exists_deBruijnNetworkLayout_of_cnf` composes this circuit
  with `exists_rule_of_circuit` when `5 * k < m`, placing the variables
  injectively at layer zero, and `exists_faithfulCircuitColoringRule_of_cnf` restates the result
  as local three-color rules.
  `exists_exactDepthDeBruijnNetworkLayout_of_cnf` is a variant with exactly `5 * k` layers,
  used for Proposition 17 of Harsha–Sudan.

## Why the statement has this shape

The main theorem `exists_faithfulDeBruijnColoringRule_of_cnf` (in
`PCP.BenSassonSudan.Theorem9`) is stated with two choices that are forced.

1. Faithfulness is demanded at the variable indices `i ≤ φ.maxVar`.
   `CNF.maxVar` is the *largest* variable index, so the range `i < φ.maxVar` would leave the
   variable `φ.maxVar` itself unconstrained.  For `φ = [[x₀]]` we have `φ.maxVar = 0`, that
   faithfulness clause would be vacuous, and the statement would read
   `CNF.eval α φ = true ↔ ∃ legal coloring` for *every* `α`, which is
   contradictory (`α = [true]` and `α = [false]` give different left-hand
   sides).
2. The size hypothesis is in terms of the total *size* of `φ`.  The bound
   `φ.maxVar + φ.length ≤ 2 ^ k` does not leave room for the clause gates: a clause is a list
   of literals of unbounded length, so a CNF with `φ.maxVar + φ.length ≤ 2 ^ k` can still contain
   `Θ(2 ^ 2k)` literal occurrences, while the whole wrapped graph has only
   `2 ^ k * m = O(k * 2 ^ k)` vertices and every vertex carries a single bit
   read by boundedly many rules.  `cnfLayoutBound` below is the (generous) bound used here.
-/

namespace PCP.BenSassonSudan

open Cslib.Logic.PL
section

noncomputable section

open scoped BigOperators

/-! ## Step 1: routing the CNF into the wrapped de Bruijn graph -/

/-- A simultaneous packet routing of the permutation `σ` in the wrapped de
Bruijn graph on `k`-bit words with `m` layers: one directed `m`-step path per
source word, ending at its image, with no two packets ever sharing a vertex.
`exists_wrappedRouting` below shows that such a routing exists when `5 * k < m`. -/
structure WrappedRouting (k m : ℕ) [NeZero k] [NeZero m]
    (σ : (Fin k → Bool) ≃ (Fin k → Bool)) where
  /-- The position of the packet starting at `w` after `t` steps. -/
  path : (Fin k → Bool) → ℕ → WrappedDeBruijnVertex k m
  /-- Each packet starts at its source word in layer zero. -/
  start : ∀ w, path w 0 = (w, 0)
  /-- Each packet ends at its target word back in layer zero. -/
  finish : ∀ w, path w m = (σ w, 0)
  /-- Consecutive positions are joined by one of the two de Bruijn branches. -/
  step : ∀ w, ∀ t < m, ∃ b : Bool,
    path w (t + 1) = wrappedDeBruijnNeighbor b (path w t)
  /-- Vertex disjointness: at every time the packets occupy distinct vertices. -/
  disjoint : ∀ t ≤ m, Function.Injective (fun w => path w t)

/-- **Simultaneous routing in the wrapped de Bruijn graph.**  Every permutation
of the `2 ^ k` source words can be routed by vertex-disjoint paths once the
number `m` of layers exceeds `5 * k` (Definition 5.5 of the paper).

This is a corollary of `exists_tailRespectingSchedule`: a routing is exactly
a list of `m` branch rules, each depending only on the retained shift tail,
whose composite is `σ`.  `PCP.BenSassonSudan.Routing.Benes` performs that reduction, with
the rearrangeability of the three-pass shuffle-exchange network as
`exists_realizesIn_omega_three_passes`. -/
theorem exists_wrappedRouting {k m : ℕ} [NeZero k] [NeZero m]
    (hm : 5 * k < m) (σ : (Fin k → Bool) ≃ (Fin k → Bool)) :
    Nonempty (WrappedRouting k m σ) := by
  obtain ⟨branches, hlen, hbranch, hword⟩ := exists_tailRespectingSchedule hm σ
  have hlen' : branches.length = m := hlen
  exact ⟨{ path := fun w t => scheduledVertexAt branches t w 0
           start := fun w => scheduledRouting_start branches w
           finish := fun w => by
             rw [scheduledRouting_finish branches hlen' w, hword]
           step := fun w t ht =>
             scheduledRouting_step branches w (by omega : t < branches.length)
           disjoint := fun t _ => scheduledRouting_disjoint branches hbranch t }⟩

/-! ## The sibling word: toggling the last bit -/

/-- Toggling the last bit of a word.

`toggleLast` is the *sibling* map of the de Bruijn graph: `(w, i)` and
`(toggleLast w, i)` have the same pair of successors
(`wrappedDeBruijnNeighbor_toggleLast`), with the two branches exchanged.  So a
local rule at `(w, i)` sees exactly the two packets passing through `(w, i)`
and `(toggleLast w, i)` at the next time step. -/
def toggleLast {k : ℕ} [NeZero k] (w : Fin k → Bool) : Fin k → Bool :=
  Function.update w (lastBit : Fin k) (!w (lastBit : Fin k))

@[simp] theorem toggleLast_lastBit {k : ℕ} [NeZero k] (w : Fin k → Bool) :
    toggleLast w (lastBit : Fin k) = !w (lastBit : Fin k) := by
  simp [toggleLast]

theorem toggleLast_of_ne {k : ℕ} [NeZero k] (w : Fin k → Bool) {j : Fin k}
    (hj : j ≠ lastBit) : toggleLast w j = w j := by
  simp [toggleLast, hj]

theorem toggleLast_ne_self {k : ℕ} [NeZero k] (w : Fin k → Bool) :
    toggleLast w ≠ w := by
  intro h
  have hlast := congrFun h (lastBit : Fin k)
  rw [toggleLast_lastBit] at hlast
  exact (Bool.not_ne_self _) hlast

theorem toggleFirst_toggleFirst {k : ℕ} [NeZero k] (w : Fin k → Bool) :
    toggleFirst (toggleFirst w) = w := by
  funext j
  by_cases hj : j = firstBit
  · subst hj
    rw [toggleFirst_eq_not, toggleFirst_eq_not, Bool.not_not]
  · rw [toggleFirst_eq_self_of_ne _ hj, toggleFirst_eq_self_of_ne _ hj]

/-- Shifting the sibling of `w` is the same as shifting `w` and toggling the
first bit: this is why `w` and `toggleLast w` have the same successors. -/
theorem cyclicShift_toggleLast {k : ℕ} [NeZero k] (w : Fin k → Bool) :
    cyclicShift (toggleLast w) = toggleFirst (cyclicShift w) := by
  funext j
  by_cases hj : j = firstBit
  · subst hj
    rw [cyclicShift_eq_lastBit, toggleFirst_eq_not, cyclicShift_eq_lastBit,
      toggleLast_lastBit]
  · rw [cyclicShift_eq_previous _ hj, toggleFirst_eq_self_of_ne _ hj,
      cyclicShift_eq_previous _ hj]
    refine toggleLast_of_ne _ ?_
    have hj' : j.val ≠ 0 := by
      intro h
      exact hj (Fin.ext (by simpa [firstBit] using h))
    have hjk : j.val < k := j.isLt
    intro hcon
    have := congrArg Fin.val hcon
    simp only [lastBit] at this
    omega

/-- The two de Bruijn successors of `(u, i)` are the two de Bruijn successors of
`(toggleLast u, i)`, with the branches exchanged. -/
theorem wrappedDeBruijnNeighbor_toggleLast {k m : ℕ} [NeZero k] [NeZero m]
    (b : Bool) (u : Fin k → Bool) (i : Fin m) :
    wrappedDeBruijnNeighbor b (toggleLast u, i) =
      wrappedDeBruijnNeighbor (!b) (u, i) := by
  cases b <;>
    simp [wrappedDeBruijnNeighbor, cyclicShift_toggleLast, toggleFirst_toggleFirst]

/-! ## Reading a routing: layers, packets and branches -/

section Routing

variable {k m : ℕ} [NeZero k] [NeZero m] {σ : (Fin k → Bool) ≃ (Fin k → Bool)}

namespace WrappedRouting

/-- The branch the packet started at `w` takes at time `t`, read from the
first bit of its next vertex relative to the false successor. -/
def branch (ρ : WrappedRouting k m σ) (w : Fin k → Bool) (t : ℕ) : Bool :=
  if t < m then
    (ρ.path w (t + 1)).1 (firstBit : Fin k) !=
      (wrappedDeBruijnNeighbor false (ρ.path w t)).1 (firstBit : Fin k)
  else false

theorem path_succ (ρ : WrappedRouting k m σ) (w : Fin k → Bool) {t : ℕ}
    (ht : t < m) :
    ρ.path w (t + 1) = wrappedDeBruijnNeighbor (ρ.branch w t) (ρ.path w t) := by
  simp only [branch, ht, ↓reduceIte]
  obtain ⟨b, hb⟩ := ρ.step w t ht
  cases b with
  | false =>
    rw [hb]
    simp
  | true =>
    rw [hb]
    simp [wrappedDeBruijnNeighbor, toggleFirst_eq_not]

/-- Every packet sits in layer `t % m` at time `t`. -/
theorem path_layer (ρ : WrappedRouting k m σ) (w : Fin k → Bool) {t : ℕ}
    (ht : t ≤ m) : (ρ.path w t).2.val = t % m := by
  induction t with
  | zero => rw [ρ.start w]; simp
  | succ n ih =>
    have hn : n < m := by omega
    rw [ρ.path_succ w hn, wrappedDeBruijnNeighbor_snd, wrappedNext_val,
      ih (by omega), Nat.mod_add_mod]

theorem path_layer_of_lt (ρ : WrappedRouting k m σ) (w : Fin k → Bool) {t : ℕ}
    (ht : t < m) : (ρ.path w t).2 = ⟨t, ht⟩ := by
  apply Fin.ext
  rw [ρ.path_layer w ht.le, Nat.mod_eq_of_lt ht]

/-- At each time the packets carry pairwise distinct words. -/
theorem word_injective (ρ : WrappedRouting k m σ) {t : ℕ} (ht : t ≤ m) :
    Function.Injective (fun w => (ρ.path w t).1) := by
  intro a b hab
  refine ρ.disjoint t ht ?_
  refine Prod.ext hab ?_
  apply Fin.ext
  rw [ρ.path_layer a ht, ρ.path_layer b ht]

/-- Hence at each time every word is carried by some packet. -/
theorem word_surjective (ρ : WrappedRouting k m σ) {t : ℕ} (ht : t ≤ m) :
    Function.Surjective (fun w => (ρ.path w t).1) :=
  Finite.surjective_of_injective (ρ.word_injective ht)

/-- The unique packet occupying the vertex `(u, i)`. -/
def packet (ρ : WrappedRouting k m σ) (i : Fin m) (u : Fin k → Bool) :
    Fin k → Bool :=
  wordOfNat k (((List.range (2 ^ k)).find?
    (fun n => wnum ((ρ.path (wordOfNat k n) i.val).1) == wnum u)).getD 0)

theorem path_packet (ρ : WrappedRouting k m σ) (i : Fin m) (u : Fin k → Bool) :
    ρ.path (ρ.packet i u) i.val = (u, i) := by
  let p : ℕ → Bool := fun n =>
    wnum ((ρ.path (wordOfNat k n) i.val).1) == wnum u
  obtain ⟨w, hw⟩ := ρ.word_surjective i.isLt.le u
  have hex : ∃ j ∈ List.range (2 ^ k), p j = true := by
    refine ⟨wnum w, List.mem_range.mpr (wnum_lt_two_pow w), ?_⟩
    simp [p, wordOfNat_wnum, hw]
  have hs : ((List.range (2 ^ k)).find? p).isSome = true := List.find?_isSome.mpr hex
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have hjp : p j = true := List.find?_some hj
  have hnum : wnum ((ρ.path (wordOfNat k j) i.val).1) = wnum u := by
    simpa only [p, beq_iff_eq] using hjp
  have hword : (ρ.path (wordOfNat k j) i.val).1 = u := wnum_injective hnum
  have h₁ : (ρ.path (ρ.packet i u) i.val).1 = u := by
    change (ρ.path (wordOfNat k (((List.range (2 ^ k)).find? p).getD 0)) i.val).1 = u
    rw [hj, Option.getD_some]
    exact hword
  have h₂ : (ρ.path (ρ.packet i u) i.val).2 = i :=
    ρ.path_layer_of_lt _ i.isLt
  exact Prod.ext h₁ h₂

theorem packet_path (ρ : WrappedRouting k m σ) {t : ℕ} (ht : t < m)
    (w : Fin k → Bool) : ρ.packet ⟨t, ht⟩ (ρ.path w t).1 = w := by
  refine ρ.word_injective (t := t) ht.le ?_
  simpa using congrArg Prod.fst (ρ.path_packet ⟨t, ht⟩ (ρ.path w t).1)

/-- The *sibling* step: the packet `toggleLast w` leaves layer zero along the
other branch out of `(w, 0)`.  This is the only place where vertex
disjointness is used to identify a second packet, and it is what lets the local
rule at `(w, 0)` read two different routed values. -/
theorem path_one_toggleLast (ρ : WrappedRouting k m σ) (hm : 1 < m)
    (w : Fin k → Bool) :
    ρ.path (toggleLast w) 1 =
      wrappedDeBruijnNeighbor (!(ρ.branch w 0)) (w, 0) := by
  have h0 : (0 : ℕ) < m := by omega
  have hw : ρ.path w 1 = wrappedDeBruijnNeighbor (ρ.branch w 0) (w, 0) := by
    have := ρ.path_succ w h0
    rwa [ρ.start w, Nat.zero_add] at this
  have hs : ρ.path (toggleLast w) 1 =
      wrappedDeBruijnNeighbor (!(ρ.branch (toggleLast w) 0)) (w, 0) := by
    have := ρ.path_succ (toggleLast w) h0
    rw [ρ.start (toggleLast w), Nat.zero_add] at this
    rw [this, wrappedDeBruijnNeighbor_toggleLast]
  have hne : ρ.path (toggleLast w) 1 ≠ ρ.path w 1 := fun h =>
    toggleLast_ne_self w (ρ.disjoint 1 (by omega) h)
  rw [hs] at hne ⊢
  rw [hw] at hne
  have hbb : ρ.branch (toggleLast w) 0 = ρ.branch w 0 := by
    by_contra hcon
    apply hne
    cases hb : ρ.branch w 0 <;> cases hb' : ρ.branch (toggleLast w) 0 <;>
      simp_all
  rw [hbb]

end WrappedRouting

/-! ## The local rules: copies along the routed paths, gates on layer zero -/

/-- The slot of `vertexColoringArgs` holding the color of the `b` branch. -/
def branchSlot (b : Bool) : Fin 3 := if b then 2 else 1

theorem vertexColoringArgs_branchSlot
    (color : WrappedDeBruijnVertex k m → Bool)
    (v : WrappedDeBruijnVertex k m) (b : Bool) :
    vertexColoringArgs color (wrappedDeBruijnNeighbor false)
        (wrappedDeBruijnNeighbor true) v (branchSlot b) =
      color (wrappedDeBruijnNeighbor b v) := by
  cases b <;> rfl

theorem vertexColoringArgs_zero
    (color : WrappedDeBruijnVertex k m → Bool)
    (v : WrappedDeBruijnVertex k m) :
    vertexColoringArgs color (wrappedDeBruijnNeighbor false)
      (wrappedDeBruijnNeighbor true) v 0 = color v := rfl

/-- The local three-color rule attached to each vertex of the wrapped graph.

Off layer zero the rule is a *copy* along the branch that the unique packet
through the vertex takes; on layer zero it is the prescribed gate `R`, whose
second and third arguments are the values arriving from the packets `w` and
`toggleLast w`. -/
def circuitRule (ρ : WrappedRouting k m σ)
    (R : (Fin k → Bool) → Bool → Bool → Bool → Prop)
    (v : WrappedDeBruijnVertex k m) : (Fin 3 → Bool) → Prop :=
  if v.2 = 0 then
    fun args => R v.1 (args 0) (args (branchSlot (ρ.branch v.1 0)))
      (args (branchSlot (!(ρ.branch v.1 0))))
  else
    fun args => args 0 = args (branchSlot (ρ.branch (ρ.packet v.2 v.1) v.2.val))

theorem circuitRule_layer_zero (ρ : WrappedRouting k m σ)
    (R : (Fin k → Bool) → Bool → Bool → Bool → Prop) (u : Fin k → Bool)
    (args : Fin 3 → Bool) :
    circuitRule ρ R (u, 0) args ↔
      R u (args 0) (args (branchSlot (ρ.branch u 0)))
        (args (branchSlot (!(ρ.branch u 0)))) := by
  simp [circuitRule]

theorem circuitRule_of_ne_zero (ρ : WrappedRouting k m σ)
    (R : (Fin k → Bool) → Bool → Bool → Bool → Prop)
    {v : WrappedDeBruijnVertex k m} (hv : v.2 ≠ 0) (args : Fin 3 → Bool) :
    circuitRule ρ R v args ↔
      args 0 = args (branchSlot (ρ.branch (ρ.packet v.2 v.1) v.2.val)) := by
  simp [circuitRule, hv]

/-- Under the copy rules a legal coloring is constant along each routed path:
the value at the far end of the path is transported back to its start. -/
theorem copy_chain (ρ : WrappedRouting k m σ)
    (color : WrappedDeBruijnVertex k m → Bool)
    (hcopy : ∀ w t, 1 ≤ t → t < m →
      color (ρ.path w t) = color (ρ.path w (t + 1)))
    (w : Fin k → Bool) :
    ∀ j t, 1 ≤ t → t + j = m → color (ρ.path w t) = color (ρ.path w m) := by
  intro j
  induction j with
  | zero =>
    intro t _ h2
    rw [show t = m by omega]
  | succ n ih =>
    intro t h1 h2
    rw [hcopy w t h1 (by omega)]
    exact ih (t + 1) (by omega) (by omega)

/-- The layer of a routed vertex is nonzero strictly between the endpoints. -/
theorem path_snd_ne_zero (ρ : WrappedRouting k m σ) (w : Fin k → Bool) {t : ℕ}
    (h1 : 1 ≤ t) (h2 : t < m) : (ρ.path w t).2 ≠ 0 := by
  rw [ρ.path_layer_of_lt w h2]
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
  omega

/-- **The graph half of Theorem 9's step 1.**  The wrapped de Bruijn graph
carries, as a local three-color constraint problem, an arbitrary *fan-in two
circuit on its layer-zero words*: for any permutation `σ` of the words and any
family `R` of ternary rules there is a local rule at every vertex whose legal
colorings restrict on layer zero exactly to the assignments `c` satisfying
`R w (c w) (c (σ w)) (c (σ (toggleLast w)))` at every word `w`.

The proof routes `σ` with `exists_wrappedRouting`, makes the rule at every
vertex off layer zero a copy along the branch its (unique, by vertex
disjointness) packet takes, and makes the rule at `(w, 0)` the gate `R w`.  The
copy chains bring `c (σ w)` back to the vertex `ρ.path w 1`, and the sibling
lemma `path_one_toggleLast` identifies the other successor of `(w, 0)` as the
first step of the packet `toggleLast w`, which carries `c (σ (toggleLast w))`.

This form does not suffice for the CNF layout.  Making every rule off layer zero a
copy collapses the whole system onto layer zero, and that collapsed system is very weak.
Indeed `σ` is a permutation, so each word is read by exactly one sibling pair
`{w, toggleLast w}` (namely `w = σ⁻¹ x`), and that pair reads exactly one pair
of words.  The constraint graph on the `2 ^ k` layer-zero bits therefore
decomposes into disjoint *cycles* of two-in two-out gates, and every cut of
such a cycle carries only two bits.  Hence the predicate a cycle imposes on the
variables placed on it is recognized by a nondeterministic four-state automaton
reading each of them exactly once, with at most `2 ^ 4 = 16` distinguishable prefix
classes after determinization.  A threshold CNF such as "at least `20` of these
`40` variables are true" needs `21` classes in every read order, so no bound on `2 ^ k`
makes this form sufficient.

The layout must therefore use the *depth* of the network, which is what the
hypothesis `5 * k < m` is for; that is `exists_deBruijnNetworkLayout_of_cnf`, in
the layer-by-layer form of `exists_layeredRule`.  This theorem isolates the
mechanism turning a routing into a labelling: copy rules along vertex-disjoint paths, sibling
identification, and the transport of values around the wrap. -/
theorem exists_layerZeroCircuitRule (hmk : 5 * k < m)
    (σ : (Fin k → Bool) ≃ (Fin k → Bool))
    (R : (Fin k → Bool) → Bool → Bool → Bool → Prop) :
    ∃ allowedBool : WrappedDeBruijnVertex k m → (Fin 3 → Bool) → Prop,
      ∀ c : (Fin k → Bool) → Bool,
        (∀ w, R w (c w) (c (σ w)) (c (σ (toggleLast w)))) ↔
          ∃ color : WrappedDeBruijnVertex k m → Bool,
            (∀ v, allowedBool v (vertexColoringArgs color
              (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v)) ∧
            ∀ w, color (w, 0) = c w := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm1 : 1 < m := by omega
  obtain ⟨ρ⟩ := exists_wrappedRouting hmk σ
  have hstep0 : ∀ u : Fin k → Bool,
      wrappedDeBruijnNeighbor (ρ.branch u 0) (u, 0) = ρ.path u 1 := by
    intro u
    have h := ρ.path_succ u (show (0 : ℕ) < m by omega)
    rw [ρ.start u, Nat.zero_add] at h
    exact h.symm
  have hstep0' : ∀ u : Fin k → Bool,
      wrappedDeBruijnNeighbor (!(ρ.branch u 0)) (u, 0) = ρ.path (toggleLast u) 1 :=
    fun u => (ρ.path_one_toggleLast hm1 u).symm
  refine ⟨circuitRule ρ R, fun c => ?_⟩
  constructor
  · intro hR
    refine ⟨fun v => if v.2 = 0 then c v.1 else c (σ (ρ.packet v.2 v.1)), ?_, ?_⟩
    · -- every local rule holds
      set color : WrappedDeBruijnVertex k m → Bool :=
        fun v => if v.2 = 0 then c v.1 else c (σ (ρ.packet v.2 v.1)) with hcolor
      have hzero : ∀ u : Fin k → Bool, color (u, 0) = c u := by
        intro u; simp [hcolor]
      have hmid : ∀ (w : Fin k → Bool) (t : ℕ), 1 ≤ t → t < m →
          color (ρ.path w t) = c (σ w) := by
        intro w t h1 h2
        have hne : (ρ.path w t).2 ≠ 0 := path_snd_ne_zero ρ w h1 h2
        have hlayer : (ρ.path w t).2 = ⟨t, h2⟩ := ρ.path_layer_of_lt w h2
        rw [hcolor]
        simp only [hne, ite_false]
        rw [hlayer, ρ.packet_path h2 w]
      intro v
      obtain ⟨u, i⟩ := v
      by_cases hi : i = 0
      · subst hi
        rw [circuitRule_layer_zero, vertexColoringArgs_zero,
          vertexColoringArgs_branchSlot, vertexColoringArgs_branchSlot,
          hstep0 u, hstep0' u, hzero u, hmid u 1 le_rfl hm1,
          hmid (toggleLast u) 1 le_rfl hm1]
        exact hR u
      · have ht : i.val < m := i.isLt
        have h1t : 1 ≤ i.val := by
          rcases Nat.eq_zero_or_pos i.val with h | h
          · exact absurd (Fin.ext (by simpa using h)) hi
          · exact h
        have hpath : ρ.path (ρ.packet i u) i.val = (u, i) := ρ.path_packet i u
        rw [circuitRule_of_ne_zero _ _ hi, vertexColoringArgs_zero,
          vertexColoringArgs_branchSlot]
        simp only []
        rw [← hpath, ← ρ.path_succ (ρ.packet i u) ht,
          hmid (ρ.packet i u) i.val h1t ht]
        by_cases hlast : i.val + 1 < m
        · rw [hmid (ρ.packet i u) (i.val + 1) (by omega) hlast]
        · rw [show i.val + 1 = m by omega, ρ.finish (ρ.packet i u), hzero]
    · intro w; simp
  · rintro ⟨color, hlegal, hc0⟩ w
    have hcopy : ∀ (w : Fin k → Bool) (t : ℕ), 1 ≤ t → t < m →
        color (ρ.path w t) = color (ρ.path w (t + 1)) := by
      intro w t h1 h2
      have hne : (ρ.path w t).2 ≠ 0 := path_snd_ne_zero ρ w h1 h2
      have hlayer : (ρ.path w t).2 = ⟨t, h2⟩ := ρ.path_layer_of_lt w h2
      have h := hlegal (ρ.path w t)
      rw [circuitRule_of_ne_zero _ _ hne, vertexColoringArgs_zero,
        vertexColoringArgs_branchSlot, hlayer, ρ.packet_path h2 w] at h
      rwa [← ρ.path_succ w h2] at h
    have hend : ∀ u : Fin k → Bool, color (ρ.path u 1) = c (σ u) := by
      intro u
      rw [copy_chain ρ color hcopy u (m - 1) 1 le_rfl (by omega), ρ.finish u,
        hc0 (σ u)]
    have hgate := hlegal (w, 0)
    rw [circuitRule_layer_zero, vertexColoringArgs_zero,
      vertexColoringArgs_branchSlot, vertexColoringArgs_branchSlot,
      hstep0 w, hstep0' w, hc0 w, hend w, hend (toggleLast w)] at hgate
    exact hgate

end Routing

/-! ## The layout half: laying a CNF out in the layer-zero circuit -/

variable {ι : Type} [LayoutLiteral ι]

/-- The number `8 * (φ.maxVar + 1 + φ.length + Σ clause lengths)` of de Bruijn words reserved
for a layout of `φ`.

One word per variable (`φ.maxVar + 1` of them), one per clause, one per literal
occurrence for the disjunction gates and one more per literal occurrence for
the fan-out copies of the variables, with a factor of two of slack for the
fixed sibling pairing of `toggleLast`.  The constant is not optimized.

The smaller bound `φ.maxVar + φ.length ≤ 2 ^ k` cannot work.  A clause is a list
of literals of unbounded length, so under that bound `φ` may contain
`Θ(4 ^ k)` literal occurrences while the whole wrapped graph has only
`2 ^ k * m = O(k * 2 ^ k)` vertices, each carrying one bit that is read by at
most three local rules. -/
def cnfLayoutBound (φ : List (List ι)) : ℕ :=
  8 * (LayoutLiteral.maxVar φ + 1 + φ.length + (φ.map (fun c => c.length)).sum)

/-! ### Colorings read layer by layer -/

/-- A coloring of the wrapped graph is the same data as one Boolean word per
layer, and a local rule is the same data as one ternary relation per layer and
word.  In those terms the constraint system is exactly a **cyclically closed
omega network** of depth `m` and width `2 ^ k`: the pair of words
`{u, toggleLast u}` in layer `i` is constrained against the pair
`{cyclicShift u, toggleFirst (cyclicShift u)}` in layer `i + 1`.

This reformulation is a lossless unpacking, and it is the form in
which the layout below is stated. -/
theorem exists_layeredRule {k m : ℕ} [NeZero k] [NeZero m]
    (Rule : Fin m → (Fin k → Bool) → Bool → Bool → Bool → Prop) :
    ∃ allowedBool : WrappedDeBruijnVertex k m → (Fin 3 → Bool) → Prop,
      ∀ color : WrappedDeBruijnVertex k m → Bool,
        (∀ v, allowedBool v (vertexColoringArgs color
            (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v)) ↔
          ∀ (i : Fin m) (u : Fin k → Bool),
            Rule i u (color (u, i)) (color (cyclicShift u, wrappedNext i))
              (color (toggleFirst (cyclicShift u), wrappedNext i)) := by
  refine ⟨fun v args => Rule v.2 v.1 (args 0) (args 1) (args 2), fun color => ?_⟩
  constructor
  · intro h i u
    exact h (u, i)
  · intro h v
    obtain ⟨u, i⟩ := v
    exact h i u

/-! ### The routing pass, as a circuit -/

/-- One shuffle-exchange stage moves every word to one of its two de Bruijn
successors. -/
theorem routingWordStep_eq_upB {k : ℕ} [NeZero k] (b : Bool) (w : Fin k → Bool) :
    routingWordStep b w =
      upB (if b then !(w (lastBit : Fin k)) else w (lastBit : Fin k)) w := by
  cases b
  · simpa [routingWordStep] using cyclicShift_eq_upB w
  · simpa [routingWordStep] using toggleFirst_cyclicShift_eq_upB w

/-- **The routing pass is a circuit.**  A word map realized by `n`
shuffle-exchange stages (`RealizesIn`, the form to which
`PCP.BenSassonSudan.Routing.Benes` reduces the wrapped routing) is realized by `n`
columns of the omega network, transporting the value at `u` to the word `f u`.

Together with `exists_rule_of_circuit` this is how a permutation of the words is applied
inside the network, as in the routing pass of `exists_omegaCircuit_of_cnf`.
`exists_realizesIn_omega_three_passes` supplies the Linial–Tarsi three-pass routing bound. -/
theorem exists_circuit_of_realizesIn {k n : ℕ} [NeZero k]
    {f : (Fin k → Bool) → (Fin k → Bool)} (hf : RealizesIn k n f) :
    ∃ steps : List (NetStep k), steps.length = n ∧
      ∀ (x : (Fin k → Bool) → Bool) (u : Fin k → Bool),
        runCircuit steps x (f u) = x u := by
  obtain ⟨branches, hlen, hbranch, hword⟩ := hf
  subst hlen
  subst hword
  induction branches with
  | nil => exact ⟨[], rfl, fun x u => rfl⟩
  | cons branch rest ih =>
    obtain ⟨steps, hsteps, hrun⟩ :=
      ih (fun b hb => hbranch b (List.mem_cons_of_mem _ hb))
    have hinj : Function.Injective (fun w => routingWordStep (branch w) w) :=
      routingWordStep_injective_of_branchRespectsShiftTail branch
        (hbranch branch List.mem_cons_self)
    obtain ⟨s, hs⟩ :=
      exists_netStep_of_successorPerm (g := fun w => routingWordStep (branch w) w)
        ⟨hinj, Finite.surjective_of_injective hinj⟩
        (fun u => ⟨_, routingWordStep_eq_upB (branch u) u⟩)
    refine ⟨s :: steps, by simp [hsteps], fun x u => ?_⟩
    rw [runCircuit_cons]
    have : scheduledWord (branch :: rest) u =
        scheduledWord rest (routingWordStep (branch u) u) := rfl
    rw [this, hrun (s.apply x) (routingWordStep (branch u) u), hs x u]

/-- **The circuit form of the layout half of step 1 of Theorem 9.**  There are a circuit
`steps` of at most `5 * k` columns of the omega network, a placement `place` injective on the
variables `i ≤ LayoutLiteral.maxVar φ`, and an output word `out` such that for every assignment `α`, `φ`
holds at `α` if and only if some layer-zero input carrying `α` at the placed words makes the
circuit output `true` at `out`.

This is `exists_deBruijnNetworkLayout_of_cnf` with the graph, the
coloring, the wrap-around and the local ternary rules removed by
`PCP.BenSassonSudan.Theorem9.OmegaCircuit`: what is left is a **circuit in the omega
(shuffle-exchange) network** of width `2 ^ k` and depth `5 * k`.  A column of
the network is a `NetStep`: at every two-in two-out box the successor with
first bit `true` copies a selected predecessor, and the successor with first bit
`false` computes an arbitrary gate of both predecessors.  (`levelRule_iff` is an
*iff*: such a column is exactly what one column of local ternary rules enforces,
and `exists_rule_of_circuit` turns a whole circuit back into a rule family, so
nothing is lost or gained by passing to this form.)

The proof builds a three-pass layout from `CnfAlloc.layout`: each pass
is `k` columns except the routing pass, which is `3 * k - 2`, so the
depth is at most `5 * k`.  The layout supplies the variable and
clause blocks used by the passes.

1. *Fan-out pass* (`k` columns; `fanoutPass`, `fanoutPass_full`).
   Give each variable `j` an aligned block of the `k`-bit words: a prefix code
   `p j` with `2 ^ (k - |p j|)` at least the number of occurrences of `j` plus
   one, and put `place j = p j ++ 0…0`.  Tracing a word `v` of layer `i` down one column of
   the selector cascade reaches `(v 1, …, v (k-1), b)`, so after `r` columns the trace has
   consumed `v 0, …, v (r-1)` and produced the chosen bits, which are exactly the code
   word read so far.  The prefix code makes the next choice a function
   of the current word, and layer `k` holds, at
   every word `v`, the layer-0 value at `place (code v)`.  Aligned power-of-two
   blocks cost at most `2 * (LayoutLiteral.maxVar φ + 1 + Σ clause lengths)` words.
2. *Routing pass* (`3 * k - 2` columns; `tabulatedRouteSteps_correct`).
   The steps `tabulatedRouteSteps` from the Linial–Tarsi construction move
   the fanned-out values from the variable-ordered layout of step 1 to the
   clause-ordered layout needed by step 3, along the permutation `CnfAlloc.routingPerm`
   read off from `L.src`.
3. *Evaluation pass* (`k` columns; `treePassNum_full`).  The words
   `0^i ++ t` of layer `i` carry the value of a complete binary tree over the
   words of layer zero sharing the prefix `t`.  The tree evaluates the CNF: each
   clause gets an aligned block, the gates take `∨` inside a clause block (with the literal's
   sign applied at depth one), `∧` above it, and `true` on the unused subtrees.
   Masks and signs are allowed because a `NetStep` gate may depend on the
   word.

Because the composite is *deterministic* (the layer-0 values outside the placed
words are never read), both directions of the equivalence are the same
computation.

On the constant `8` of `cnfLayoutBound`: the two layouts used above need
`2 * (LayoutLiteral.maxVar φ + 1 + Σ clause lengths)` words (variable order) and
`2 * Σ clause lengths` words (clause order), so the hypothesis
`8 * (LayoutLiteral.maxVar φ + 1 + φ.length + Σ clause lengths) ≤ 2 ^ k` leaves room, and
the depth `5 * k` contains the `k + (3 * k - 2) + k` columns. -/
theorem exists_omegaCircuit_of_cnf (φ : List (List ι)) (k : ℕ) [NeZero k]
    (hk : cnfLayoutBound φ ≤ 2 ^ k) :
    ∃ (steps : List (NetStep k)) (place : ℕ → (Fin k → Bool))
      (out : Fin k → Bool),
      steps.length ≤ 5 * k ∧
      Set.InjOn place {i | i ≤ LayoutLiteral.maxVar φ} ∧
      ∀ α : ℕ → Bool,
        (evalLayoutCNF α φ = true ↔
          ∃ x : (Fin k → Bool) → Bool,
            (∀ j, j ≤ LayoutLiteral.maxVar φ → x (place j) = α j) ∧
            runCircuit steps x out = true) := by
  classical
  let L := CnfAlloc.layout φ k hk
  -- The routing map: the word feeding `v` is the word of `L.src`.
  let eh : Equiv.Perm (Fin k → Bool) := CnfAlloc.routingPerm φ k hk
  have heh : ∀ v : Fin k → Bool, eh v = wordOfNat k (L.src (wnum v)) := fun _ => rfl
  -- The fan-out, routing and evaluation passes.
  let fsteps := fanoutPass L.blocks k
  have hflen : fsteps.length = k := (fanoutPass_full L.blocks).1
  have hfspec : ∀ (x : (Fin k → Bool) → Bool) (v : Fin k → Bool),
      runCircuit fsteps x v = x (L.blocks.rep v) := (fanoutPass_full L.blocks).2
  let rsteps := tabulatedRouteSteps eh.symm
  have hrlen : rsteps.length = 3 * k - 2 := tabulatedRouteSteps_length _
  have hrspec : ∀ (x : (Fin k → Bool) → Bool) (u : Fin k → Bool),
      runCircuit rsteps x (eh.symm u) = x u := tabulatedRouteSteps_correct eh.symm
  let tsteps := treePass (treeGate k L.gate) k
  have htlen : tsteps.length = k := (treePassNum_full L.gate).1
  have htspec : ∀ x : (Fin k → Bool) → Bool,
      runCircuit tsteps x (fun _ => false) =
        nodeVal L.gate (fun n => x (wordOfNat k n)) k 0 :=
    (treePassNum_full L.gate).2
  refine ⟨fsteps ++ rsteps ++ tsteps, fun j => wordOfNat k (L.vbase j),
    (fun _ => false), ?_, ?_, ?_⟩
  · simp [hflen, hrlen, htlen]; omega
  · intro i hi j hj hij
    have h1 : L.vbase i = L.vbase j := by
      have := congrArg (wnum (k := k)) hij
      rwa [wnum_wordOfNat (L.vbase_lt _ hi), wnum_wordOfNat (L.vbase_lt _ hj)] at this
    exact L.vbase_inj i j hi hj h1
  · -- the composite circuit computes `φ` at every input carrying the assignment
    have key : ∀ (α : ℕ → Bool) (x : (Fin k → Bool) → Bool),
        (∀ j, j ≤ LayoutLiteral.maxVar φ → x (wordOfNat k (L.vbase j)) = α j) →
        runCircuit (fsteps ++ rsteps ++ tsteps) x (fun _ => false)
          = evalLayoutCNF α φ := by
      intro α x hx
      rw [runCircuit_append, runCircuit_append, htspec]
      refine L.nodeVal_root α _ ?_
      intro n ℓ hn hℓ
      have hvar : (LayoutLiteral.variableIndex ℓ) ≤ LayoutLiteral.maxVar φ := L.leafLit_var_le hn hℓ
      have h1 : runCircuit rsteps (runCircuit fsteps x) (wordOfNat k n)
          = runCircuit fsteps x (eh (wordOfNat k n)) := by
        have h2 := hrspec (runCircuit fsteps x) (eh (wordOfNat k n))
        rwa [Equiv.symm_apply_apply] at h2
      have h2 : eh (wordOfNat k n) = wordOfNat k (L.src n) := by
        rw [heh, wnum_wordOfNat hn]
      have h3 : L.blocks.rep (wordOfNat k (L.src n)) = wordOfNat k (L.vbase (LayoutLiteral.variableIndex ℓ)) := by
        refine wnum_injective ?_
        rw [L.wnum_rep, wnum_wordOfNat (L.src_lt _ hn),
          wnum_wordOfNat (L.vbase_lt _ hvar)]
        exact L.src_block n ℓ hn hℓ
      simp only [h1, hfspec, h2, h3]
      exact hx _ hvar
    intro α
    constructor
    · intro hα
      refine ⟨fun w => α (if h : ∃ j, j ≤ LayoutLiteral.maxVar φ ∧ wordOfNat k (L.vbase j) = w
          then h.choose else 0), ?_, ?_⟩
      · intro j hj
        have hex : ∃ i, i ≤ LayoutLiteral.maxVar φ ∧ wordOfNat k (L.vbase i) = wordOfNat k (L.vbase j) :=
          ⟨j, hj, rfl⟩
        simp only [hex, ↓reduceDIte]
        obtain ⟨hle, heq⟩ := hex.choose_spec
        have h1 : L.vbase hex.choose = L.vbase j := by
          have := congrArg (wnum (k := k)) heq
          rwa [wnum_wordOfNat (L.vbase_lt _ hle), wnum_wordOfNat (L.vbase_lt _ hj)] at this
        rw [L.vbase_inj _ _ hle hj h1]
      · rw [key α _ ?_, hα]
        intro j hj
        have hex : ∃ i, i ≤ LayoutLiteral.maxVar φ ∧ wordOfNat k (L.vbase i) = wordOfNat k (L.vbase j) :=
          ⟨j, hj, rfl⟩
        simp only [hex, ↓reduceDIte]
        obtain ⟨hle, heq⟩ := hex.choose_spec
        have h1 : L.vbase hex.choose = L.vbase j := by
          have := congrArg (wnum (k := k)) heq
          rwa [wnum_wordOfNat (L.vbase_lt _ hle), wnum_wordOfNat (L.vbase_lt _ hj)] at this
        rw [L.vbase_inj _ _ hle hj h1]
    · rintro ⟨x, hx, hrun⟩
      rw [key α x hx] at hrun
      exact hrun

namespace CnfLayout

variable {φ : List (List ι)} {k : ℕ} (L : CnfLayout φ k)

/-- The two unary checks on the children of the root that remain after omitting
the last conjunction column of the CNF evaluation pass. -/
def rootAccept (u : Fin k → Bool) (a : Bool) : Bool :=
  (!(wnum u == wnum (dn false (fun _ : Fin k => false))) ||
      (if L.usedNode (k - 1) 0 then a else true)) &&
    (!(wnum u == wnum (dn true (fun _ : Fin k => false))) ||
      (if L.usedNode (k - 1) 1 then a else true))

theorem rootAccept_iff (u : Fin k → Bool) (a : Bool) :
    L.rootAccept u a = true ↔
      (u = dn false (fun _ => false) →
        (if L.usedNode (k - 1) 0 then a else true) = true) ∧
      (u = dn true (fun _ => false) →
        (if L.usedNode (k - 1) 1 then a else true) = true) := by
  simp only [rootAccept, Bool.and_eq_true]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · intro hu
      subst u
      simpa using ha
    · intro hu
      subst u
      simpa using hb
  · rintro ⟨ha, hb⟩
    constructor
    · by_cases hu : u = dn false (fun _ => false)
      · subst u
        simpa using ha rfl
      · have hnum : wnum u ≠ wnum (dn false (fun _ => false)) :=
          fun h => hu (wnum_injective h)
        simp [hnum]
    · by_cases hu : u = dn true (fun _ => false)
      · subst u
        simpa using hb rfl
      · have hnum : wnum u ≠ wnum (dn true (fun _ => false)) :=
          fun h => hu (wnum_injective h)
        simp [hnum]

/-- The separate checks on the two root children are exactly the final root
gate.  This is the algebraic step that saves the last circuit column when the
network has exactly `5 * k` cyclic layers. -/
theorem forall_rootAccept_iff_gate (z : (Fin k → Bool) → Bool) :
    (∀ u, L.rootAccept u (z u) = true) ↔
      L.gate k 0 (z (dn false (fun _ => false)))
        (z (dn true (fun _ => false))) = true := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos _
  have hbexp : L.bexp 0 < k := L.bexp_lt 0 hpos
  have htop : ¬ k ≤ L.bexp (0 * 2 ^ k) := by
    simpa using (not_le_of_gt hbexp)
  rw [gate, ite_eq_right htop]
  simp only [Bool.and_eq_true]
  simp only [rootAccept_iff]
  constructor
  · intro h
    exact ⟨(h _).1 rfl, (h _).2 rfl⟩
  · rintro ⟨h0, h1⟩ u
    exact ⟨fun hu => hu ▸ h0, fun hu => hu ▸ h1⟩

end CnfLayout

/-- The local Boolean rule of the exact-depth CNF layout: the fan-out pass, the routing pass
and the first `k - 1` columns of the evaluation pass, followed by the root checks
`CnfLayout.rootAccept`. -/
def cnfExactDepthRule (φ : List (List ι)) (k : ℕ) [NeZero k]
    (hk : cnfLayoutBound φ ≤ 2 ^ k) :
    Fin (5 * k) → (Fin k → Bool) → Bool → Bool → Bool → Bool :=
  let L := CnfAlloc.layout φ k hk
  let eh : Equiv.Perm (Fin k → Bool) := CnfAlloc.routingPerm φ k hk
  circuitRuleWithFinal
    (fanoutPass L.blocks k ++ tabulatedRouteSteps eh.symm ++
      treePass (treeGate k L.gate) (k - 1)) L.rootAccept

/-- The variable placement emitted by the exact-depth CNF layout. -/
def cnfExactDepthPlace (φ : List (List ι)) (k : ℕ) [NeZero k]
    (hk : cnfLayoutBound φ ≤ 2 ^ k) (j : ℕ) : Fin k → Bool :=
  wordOfNat k ((CnfAlloc.layout φ k hk).vbase j)

/-- **The exact-depth CNF layout used for Proposition 17 of Harsha–Sudan**
(`PCP.HarshaSudan.booleanRuleColorProblem_reduction`).  The placement `cnfExactDepthPlace` is
injective on the variables; at the last layer the rule `cnfExactDepthRule` does not depend on
its two neighbor colors; and for every assignment `α`, `φ` holds at `α` if and only if some
labelling of the `5 * k` layers satisfies the rule everywhere and carries `α` at the placed
words of layer zero.

The fan-out and routing passes use `k + (3 * k - 2)` columns. The evaluation pass
uses only its first `k - 1` columns; the next layer checks the two
children of the root separately, and the final two layers accept. Since the root gate is their
guarded conjunction, `CnfLayout.forall_rootAccept_iff_gate` shows that these checks are
equivalent to evaluating the omitted final column and testing its output.
Thus the construction uses exactly `5 * k` layers and imposes no fixed-point constraint at the
wraparound. -/
theorem exists_exactDepthDeBruijnNetworkLayout_of_cnf (φ : List (List ι))
    (k : ℕ) [NeZero k] (hk : cnfLayoutBound φ ≤ 2 ^ k) :
    Set.InjOn (cnfExactDepthPlace φ k hk) {i | i ≤ LayoutLiteral.maxVar φ} ∧
      (∀ (i : Fin (5 * k)) (u : Fin k → Bool) (a t0 t1 t0' t1' : Bool),
        i.val + 1 = 5 * k →
          (cnfExactDepthRule φ k hk i u a t0 t1 = true ↔
            cnfExactDepthRule φ k hk i u a t0' t1' = true)) ∧
        ∀ α : ℕ → Bool,
          (evalLayoutCNF α φ = true ↔
            ∃ c : Fin (5 * k) → (Fin k → Bool) → Bool,
              (∀ (i : Fin (5 * k)) (u : Fin k → Bool),
                cnfExactDepthRule φ k hk i u (c i u) (c (wrappedNext i) (cyclicShift u))
                  (c (wrappedNext i) (toggleFirst (cyclicShift u))) = true) ∧
              ∀ j, j ≤ LayoutLiteral.maxVar φ → c 0 (cnfExactDepthPlace φ k hk j) = α j) := by
  classical
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have : NeZero (5 * k) := ⟨by omega⟩
  let L := CnfAlloc.layout φ k hk
  let eh : Equiv.Perm (Fin k → Bool) := CnfAlloc.routingPerm φ k hk
  have heh : ∀ v : Fin k → Bool, eh v = wordOfNat k (L.src (wnum v)) := fun _ => rfl
  let fsteps := fanoutPass L.blocks k
  have hflen : fsteps.length = k := (fanoutPass_full L.blocks).1
  have hfspec : ∀ (x : (Fin k → Bool) → Bool) (v : Fin k → Bool),
      runCircuit fsteps x v = x (L.blocks.rep v) := (fanoutPass_full L.blocks).2
  let rsteps := tabulatedRouteSteps eh.symm
  have hrlen : rsteps.length = 3 * k - 2 := tabulatedRouteSteps_length _
  have hrspec : ∀ (x : (Fin k → Bool) → Bool) (u : Fin k → Bool),
      runCircuit rsteps x (eh.symm u) = x u := tabulatedRouteSteps_correct eh.symm
  let tsteps := treePass (treeGate k L.gate) (k - 1)
  have htlen : tsteps.length = k - 1 :=
    (treePass_correct (treeGate k L.gate) (k - 1) (by omega)).1
  have htspec : ∀ (x : (Fin k → Bool) → Bool) (v : Fin k → Bool),
      (∀ j : Fin k, j.val < k - 1 → v j = false) →
      runCircuit tsteps x v = treeVal (treeGate k L.gate) x (k - 1) v :=
    (treePass_correct (treeGate k L.gate) (k - 1) (by omega)).2
  have hprefix : (fsteps ++ rsteps ++ tsteps).length < 5 * k := by
    simp [hflen, hrlen, htlen]
    omega
  let Rule : Fin (5 * k) → (Fin k → Bool) → Bool → Bool → Bool → Bool :=
    cnfExactDepthRule φ k hk
  have hRule := circuitRuleWithFinal_spec
    (fsteps ++ rsteps ++ tsteps) hprefix L.rootAccept
  change Set.InjOn (fun j => wordOfNat k (L.vbase j)) {i | i ≤ LayoutLiteral.maxVar φ} ∧
    (∀ (i : Fin (5 * k)) (u : Fin k → Bool) (a t0 t1 t0' t1' : Bool),
      i.val + 1 = 5 * k →
        (Rule i u a t0 t1 = true ↔ Rule i u a t0' t1' = true)) ∧
    ∀ α : ℕ → Bool,
      (evalLayoutCNF α φ = true ↔
        ∃ c : Fin (5 * k) → (Fin k → Bool) → Bool,
          (∀ (i : Fin (5 * k)) (u : Fin k → Bool),
            Rule i u (c i u) (c (wrappedNext i) (cyclicShift u))
              (c (wrappedNext i) (toggleFirst (cyclicShift u))) = true) ∧
          ∀ j, j ≤ LayoutLiteral.maxVar φ → c 0 (wordOfNat k (L.vbase j)) = α j)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj hij
    have h1 : L.vbase i = L.vbase j := by
      have := congrArg (wnum (k := k)) hij
      rwa [wnum_wordOfNat (L.vbase_lt _ hi), wnum_wordOfNat (L.vbase_lt _ hj)] at this
    exact L.vbase_inj i j hi hj h1
  · intro i u a t0 t1 t0' t1' hi
    apply hRule.1
    simp only [List.length_append, hflen, hrlen, htlen]
    omega
  · intro α
    have key : ∀ x : (Fin k → Bool) → Bool,
        (∀ j, j ≤ LayoutLiteral.maxVar φ → x (wordOfNat k (L.vbase j)) = α j) →
        ((∀ u, L.rootAccept u
            (runCircuit (fsteps ++ rsteps ++ tsteps) x u) = true) ↔
          evalLayoutCNF α φ = true) := by
      intro x hx
      rw [L.forall_rootAccept_iff_gate]
      let y := runCircuit rsteps (runCircuit fsteps x)
      have hchild (b : Bool) :
          runCircuit tsteps y (dn b (fun _ : Fin k => false)) =
            nodeVal L.gate (fun n => y (wordOfNat k n)) (k - 1)
              (if b then 1 else 0) := by
        rw [htspec y _ (by
          intro j hj
          have hjk : j.val + 1 < k := by omega
          simp [dn, hjk])]
        rw [treeVal_eq_nodeVal L.gate y (k - 1) (by omega) _
          (by
            intro j hj
            have hjk : j.val + 1 < k := by omega
            simp [dn, hjk])]
        rw [wnum_dn b (fun _ : Fin k => false) (by simp), wnum_false]
        simp
      rw [runCircuit_append, runCircuit_append]
      change L.gate k 0
          (runCircuit tsteps y (dn false (fun _ : Fin k => false)))
          (runCircuit tsteps y (dn true (fun _ : Fin k => false))) = true ↔ _
      rw [hchild false, hchild true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hz : ∀ n ℓ, n < 2 ^ k → L.leafLit n = some ℓ →
          (fun q => y (wordOfNat k q)) n =
            α (LayoutLiteral.variableIndex ℓ) := by
        intro n ℓ hn hℓ
        change y (wordOfNat k n) = _
        have hvar : (LayoutLiteral.variableIndex ℓ) ≤ LayoutLiteral.maxVar φ := L.leafLit_var_le hn hℓ
        have h1 : y (wordOfNat k n) =
            runCircuit fsteps x (eh (wordOfNat k n)) := by
          dsimp only [y]
          have h2 := hrspec (runCircuit fsteps x) (eh (wordOfNat k n))
          rwa [Equiv.symm_apply_apply] at h2
        have h2 : eh (wordOfNat k n) = wordOfNat k (L.src n) := by
          rw [heh, wnum_wordOfNat hn]
        have h3 : L.blocks.rep (wordOfNat k (L.src n)) =
            wordOfNat k (L.vbase (LayoutLiteral.variableIndex ℓ)) := by
          refine wnum_injective ?_
          rw [L.wnum_rep, wnum_wordOfNat (L.src_lt _ hn),
            wnum_wordOfNat (L.vbase_lt _ hvar)]
          exact L.src_block n ℓ hn hℓ
        rw [h1, h2, hfspec, h3]
        exact hx _ hvar
      have hroot := L.nodeVal_root α (fun n => y (wordOfNat k n)) hz
      have hnode : L.gate k 0
          (nodeVal L.gate (fun n => y (wordOfNat k n)) (k - 1) 0)
          (nodeVal L.gate (fun n => y (wordOfNat k n)) (k - 1) 1) =
          nodeVal L.gate (fun n => y (wordOfNat k n)) k 0 := by
        cases k with
        | zero => omega
        | succ d => rfl
      rw [hnode, hroot]
    constructor
    · intro hα
      let x : (Fin k → Bool) → Bool :=
        fun w => α (if h : ∃ j, j ≤ LayoutLiteral.maxVar φ ∧ wordOfNat k (L.vbase j) = w
          then h.choose else 0)
      have hx : ∀ j, j ≤ LayoutLiteral.maxVar φ → x (wordOfNat k (L.vbase j)) = α j := by
        intro j hj
        have hex : ∃ i, i ≤ LayoutLiteral.maxVar φ ∧ wordOfNat k (L.vbase i) =
            wordOfNat k (L.vbase j) := ⟨j, hj, rfl⟩
        simp only [x, hex, ↓reduceDIte]
        obtain ⟨hle, heq⟩ := hex.choose_spec
        have h1 : L.vbase hex.choose = L.vbase j := by
          have := congrArg (wnum (k := k)) heq
          rwa [wnum_wordOfNat (L.vbase_lt _ hle),
            wnum_wordOfNat (L.vbase_lt _ hj)] at this
        rw [L.vbase_inj _ _ hle hj h1]
      have hfinal := (key x hx).mpr hα
      obtain ⟨c, hc, hc0⟩ := (hRule.2 x).mp hfinal
      exact ⟨c, hc, fun j hj => by rw [hc0]; exact hx j hj⟩
    · rintro ⟨c, hc, hplace⟩
      have hfinal := (hRule.2 (c 0)).mpr ⟨c, hc, rfl⟩
      exact (key (c 0) hplace).mp hfinal

/-- **The layout half of step 1 of Theorem 9.**

If `cnfLayoutBound φ ≤ 2 ^ k` and `5 * k < m`, a
CNF is evaluated by the wrapped de Bruijn network: there are a ternary rule at every
layer and word, and an injective placement of the variables in layer
zero, such that for *every* assignment `α` the formula holds at `α` exactly
when the network has a solution carrying `α` at the placed variables.

By `exists_layeredRule` this is exactly the local three-color constraint
problem on the wrapped graph, with the coloring read layer by layer; the
arithmetization that takes it as input is in `PCP.BenSassonSudan.Coloring.CSP`.

The proof is the composition of `exists_omegaCircuit_of_cnf` (the circuit
layout of `φ` in the omega network of width `2 ^ k` and depth `5 * k`) with
`exists_rule_of_circuit` (an omega-network circuit of depth below the
layer count is a family of local ternary rules whose colorings with layer zero
`x` exist exactly when the circuit accepts `x`).

The layer-zero circuit of `exists_layerZeroCircuitRule` (copy rules everywhere except layer
zero) would not suffice for this statement; see the explanation in its docstring. -/
theorem exists_deBruijnNetworkLayout_of_cnf (φ : List (List ι))
    (k m : ℕ) [NeZero k] [NeZero m]
    (hk : cnfLayoutBound φ ≤ 2 ^ k) (hm : 5 * k < m) :
    ∃ (Rule : Fin m → (Fin k → Bool) → Bool → Bool → Bool → Prop)
      (place : ℕ → (Fin k → Bool)),
      Set.InjOn place {i | i ≤ LayoutLiteral.maxVar φ} ∧
      ∀ α : ℕ → Bool,
        (evalLayoutCNF α φ = true ↔
          ∃ c : Fin m → (Fin k → Bool) → Bool,
            (∀ (i : Fin m) (u : Fin k → Bool),
              Rule i u (c i u) (c (wrappedNext i) (cyclicShift u))
                (c (wrappedNext i) (toggleFirst (cyclicShift u)))) ∧
            ∀ j, j ≤ LayoutLiteral.maxVar φ → c 0 (place j) = α j) := by
  obtain ⟨steps, place, out, hlen, hinj, hspec⟩ := exists_omegaCircuit_of_cnf φ k hk
  obtain ⟨Rule, hRule⟩ :=
    exists_rule_of_circuit (m := m) steps (by omega) out
  refine ⟨Rule, place, hinj, fun α => ?_⟩
  rw [hspec α]
  constructor
  · rintro ⟨x, hx, hrun⟩
    obtain ⟨c, hc, hc0⟩ := (hRule x).mp hrun
    exact ⟨c, hc, fun j hj => by rw [hc0]; exact hx j hj⟩
  · rintro ⟨c, hc, hplace⟩
    exact ⟨c 0, hplace, (hRule (c 0)).mpr ⟨c, hc, rfl⟩⟩

/-- **Step 1 of Theorem 9, on the wrapped de Bruijn graph.**  The two halves
composed: `exists_deBruijnNetworkLayout_of_cnf` lays out the CNF across the
full-depth network, and `exists_layeredRule` converts its ternary rules to
local three-color constraints on the wrapped graph.

The statement is *variable-faithful*: it quantifies over every assignment `α`
and produces an injective placement of the variables at distinct vertices, so
no degenerate rule can satisfy it. -/
theorem exists_faithfulCircuitColoringRule_of_cnf (φ : List (List ι))
    {k m : ℕ} [NeZero k] [NeZero m] (hk : cnfLayoutBound φ ≤ 2 ^ k)
    (hm : 5 * k < m) :
    ∃ (allowedBool : WrappedDeBruijnVertex k m → (Fin 3 → Bool) → Prop)
      (place : ℕ → WrappedDeBruijnVertex k m),
      Set.InjOn place {i | i ≤ LayoutLiteral.maxVar φ} ∧
      ∀ α : ℕ → Bool,
        (evalLayoutCNF α φ = true ↔
          ∃ color : WrappedDeBruijnVertex k m → Bool,
            (∀ v, allowedBool v (vertexColoringArgs color
              (wrappedDeBruijnNeighbor false) (wrappedDeBruijnNeighbor true) v)) ∧
            ∀ i, i ≤ LayoutLiteral.maxVar φ → color (place i) = α i) := by
  obtain ⟨Rule, place, hinj, hlayout⟩ :=
    exists_deBruijnNetworkLayout_of_cnf φ k m hk hm
  obtain ⟨allowedBool, hrule⟩ := exists_layeredRule Rule
  refine ⟨allowedBool, fun j => (place j, 0), ?_, fun α => ?_⟩
  · intro i hi j hj hij
    exact hinj hi hj (congrArg Prod.fst hij)
  · constructor
    · intro hα
      obtain ⟨c, hc, hcplace⟩ := (hlayout α).mp hα
      exact ⟨fun v => c v.2 v.1, (hrule _).mpr (fun i u => hc i u),
        fun j hj => hcplace j hj⟩
    · rintro ⟨color, hlegal, hcplace⟩
      exact (hlayout α).mpr
        ⟨fun i u => color (u, i), (hrule color).mp hlegal, fun j hj => hcplace j hj⟩

end

end
end PCP.BenSassonSudan
