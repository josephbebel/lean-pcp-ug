import PCP.Dinur.Powering.Multiset
import PCP.Dinur.Composition
import PCP.Dinur.MainStep.LongCodeLocal

/-!
# The complete local gadget in the MRY contrived powering example

In the appendix of Moshkovitz–Ramnarayan–Yuen (MRY), the contrived graph-powering example
replaces each assignment-tester gadget by a complete local gadget before taking the two-step
power. The soundness argument then reads a base constraint from the common witness carried by a
powered edge: once the powered labels have a global decoding, the witness agrees with that
decoding at every endpoint seated in the ball (`seat`).

This file proves that local step, together with the constant bound on the support of one local
gadget, the support-restricted occurrence composition, its regularization (edges doubled, then
padded with full-relation self-loops), the assignment-level rejection count of Step 3 of the
appendix, and the normalization of that count by the edge numbers of the occurrence carrier. The
main result is
`occurrenceSupportRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT`.
The assignment-tester theorem itself, and the coverage of every base edge by a two-step powered
edge, are not proved here.
-/

namespace Games.MRY

open PCP
open PCP.Dinur
open PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.MultisetPowering

noncomputable section

/-- If the labels of a satisfying assignment `τ` of the `t`-step power are the restrictions of a
global assignment `σ`, then `σ` satisfies every base edge occurrence whose endpoints lie in the
balls around the endpoints of a powered edge. -/
theorem base_occurrence_satisfied_of_power_edge_of_global_decode
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (τ : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (hdecode : ∀ u : V, ∀ i : Fin (ballCap d t),
      τ u i = σ (seat G hreg t u i))
    (hpow : (power G hreg t).Satisfies τ)
    {u v : V}
    (hepow :
      ({ fst := u, snd := v, rel := poweredRel G hreg t u v } :
        ConstraintEdge V (BallAlphabet (S := S) d t)) ∈ powerEdges G hreg t)
    (r : Occ G)
    (hfst : (occAt G r).fst ∈
      ballFinset G hreg t u ∪ ballFinset G hreg t v)
    (hsnd : (occAt G r).snd ∈
      ballFinset G hreg t u ∪ ballFinset G hreg t v) :
    SatisfiesEdge σ (occAt G r) := by
  let ep : ConstraintEdge V (BallAlphabet (S := S) d t) :=
    { fst := u, snd := v, rel := poweredRel G hreg t u v }
  have hep : ep ∈ (power G hreg t).edges := by
    change ep ∈ powerEdges G hreg t
    simpa [ep] using hepow
  have hepsat : SatisfiesEdge τ ep := hpow ep hep
  have hpowered : (τ u, τ v) ∈ poweredRel G hreg t u v := by
    simpa [ep, SatisfiesEdge] using hepsat
  obtain ⟨ω, hu, hv, hlocal⟩ :=
    (mem_poweredRel G hreg t u v).mp hpowered
  have hω_of_u {x : V} {i : Fin (ballCap d t)}
      (hseat : seat G hreg t u i = x) : ω x = σ x := by
    calc
      ω x = ω (seat G hreg t u i) := by rw [hseat]
      _ = τ u i := (hu i).symm
      _ = σ (seat G hreg t u i) := hdecode u i
      _ = σ x := by rw [hseat]
  have hω_of_v {x : V} {i : Fin (ballCap d t)}
      (hseat : seat G hreg t v i = x) : ω x = σ x := by
    calc
      ω x = ω (seat G hreg t v i) := by rw [hseat]
      _ = τ v i := (hv i).symm
      _ = σ (seat G hreg t v i) := hdecode v i
      _ = σ x := by rw [hseat]
  have hωfst : ω (occAt G r).fst = σ (occAt G r).fst := by
    rcases Finset.mem_union.mp hfst with hfst | hfst
    · obtain ⟨i, hi⟩ := seat_surjOn_ball G hreg t u
        hfst
      exact hω_of_u hi
    · obtain ⟨i, hi⟩ := seat_surjOn_ball G hreg t v
        hfst
      exact hω_of_v hi
  have hωsnd : ω (occAt G r).snd = σ (occAt G r).snd := by
    rcases Finset.mem_union.mp hsnd with hsnd | hsnd
    · obtain ⟨i, hi⟩ := seat_surjOn_ball G hreg t u
        hsnd
      exact hω_of_u hi
    · obtain ⟨i, hi⟩ := seat_surjOn_ball G hreg t v
        hsnd
      exact hω_of_v hi
  have hωsat : SatisfiesEdge ω (occAt G r) := hlocal r hfst hsnd
  unfold SatisfiesEdge at hωsat ⊢
  rw [← hωfst, ← hωsnd]
  exact hωsat

/-- If a subgraph `H` of `G` lying inside the radius-2 ball of `u` is unsatisfiable, every powered
relation out of `u` is empty. -/
theorem poweredRel_eq_empty_of_unsatisfiable_local_block
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G H : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (u v : V)
    (hsub : ∀ e, e ∈ H.edges → e ∈ G.edges)
    (hball : ∀ e, e ∈ H.edges →
      e.fst ∈ ballFinset G hreg 2 u ∧ e.snd ∈ ballFinset G hreg 2 u)
    (hunsat : ¬ H.Satisfiable) :
    poweredRel G hreg 2 u v = ∅ := by
  classical
  have hnonempty : ¬ (poweredRel G hreg 2 u v).Nonempty := by
    rintro ⟨ab, hab⟩
    obtain ⟨ω, hu, hv, hlocal⟩ :=
      (mem_poweredRel G hreg 2 u v).mp hab
    apply hunsat
    refine ⟨ω, ?_⟩
    intro e he
    have heG : e ∈ G.edges := hsub e he
    have hmem : e ∈ occList G := by
      unfold occList
      exact Multiset.mem_toList.mpr heG
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
    have hoc : occAt G r = e := hr
    have hfst : (occAt G r).fst ∈ ballFinset G hreg 2 u := by
      rw [hoc]
      exact (hball e he).1
    have hsnd : (occAt G r).snd ∈ ballFinset G hreg 2 u := by
      rw [hoc]
      exact (hball e he).2
    have hsat := hlocal r
      (Finset.mem_union_left _ hfst)
      (Finset.mem_union_left _ hsnd)
    simpa [hoc] using hsat
  exact Finset.not_nonempty_iff_eq_empty.mp hnonempty

theorem exists_power_edge_covering_occurrence_of_has_self_loops
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (r : Occ G) :
    ∃ choices : Fin 2 → Fin d,
      walkEnd G hreg 2 (occAt G r).fst choices = (occAt G r).snd ∧
      ({ fst := (occAt G r).fst, snd := (occAt G r).snd,
          rel := poweredRel G hreg 2 (occAt G r).fst (occAt G r).snd } :
        ConstraintEdge V (BallAlphabet (S := S) d 2)) ∈ powerEdges G hreg 2 := by
  let x : V := (occAt G r).fst
  obtain ⟨e, he, hef, hes⟩ := hloops x
  have hmem : e ∈ occList G := by
    unfold occList
    exact Multiset.mem_toList.mpr he
  obtain ⟨r0, hr0⟩ := List.mem_iff_get.mp hmem
  have hr0fst : (occAt G r0).fst = x := by
    change ((occList G).get r0).fst = x
    rw [hr0]
    exact hef
  have hr0snd : (occAt G r0).snd = x := by
    change ((occList G).get r0).snd = x
    rw [hr0]
    exact hes
  let loopIndex : Fin d :=
    outgoingDartFinEquiv G hreg x
      ⟨(r0, true), by rw [dartSrc_true]; exact hr0fst⟩
  have hloopDart : dartAt G hreg x loopIndex = (r0, true) := by
    unfold loopIndex dartAt
    rw [Equiv.symm_apply_apply]
  let edgeIndex : Fin d :=
    outgoingDartFinEquiv G hreg x
      ⟨(r, true), by rw [dartSrc_true]⟩
  have hedgeDart : dartAt G hreg x edgeIndex = (r, true) := by
    unfold edgeIndex dartAt
    rw [Equiv.symm_apply_apply]
  let choices : Fin 2 → Fin d :=
    Fin.cons loopIndex (fun _ : Fin 1 => edgeIndex)
  have hwalk : walkEnd G hreg 2 x choices = (occAt G r).snd := by
    simp [choices, walkEnd, hloopDart, hedgeDart, dartTgt_true, hr0snd]
  refine ⟨choices, ?_, ?_⟩
  · simpa [x] using hwalk
  rw [mem_powerEdges G hreg 2]
  refine ⟨x, choices, ?_⟩
  simp only [hwalk]
  rfl

theorem exists_power_edge_from_to_of_ball_of_has_self_loops
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (u x : V)
    (hx : x ∈ ballFinset G hreg 2 u) :
    ∃ choices : Fin 2 → Fin d,
      walkEnd G hreg 2 u choices = x ∧
      ({fst := u, snd := x, rel := poweredRel G hreg 2 u x} :
        ConstraintEdge V (BallAlphabet (S := S) d 2)) ∈
        powerEdges G hreg 2 := by
  rw [mem_ballFinset] at hx
  obtain ⟨n, hn, choices, hwalk⟩ := hx
  have hnlt : n < 2 := by
    have h := Finset.mem_range.mp hn
    simp [ballRadius] at h
    omega
  have hnle : n ≤ 1 := by omega
  interval_cases n
  · have hxu : x = u := by
      simpa using hwalk.symm
    obtain ⟨e, he, hef, hes⟩ := hloops u
    have hmem : e ∈ occList G := by
      unfold occList
      exact Multiset.mem_toList.mpr he
    obtain ⟨r0, hr0⟩ := List.mem_iff_get.mp hmem
    have hr0fst : (occAt G r0).fst = u := by
      change ((occList G).get r0).fst = u
      rw [hr0]
      exact hef
    have hr0snd : (occAt G r0).snd = u := by
      change ((occList G).get r0).snd = u
      rw [hr0]
      exact hes
    let loopIndex : Fin d :=
      outgoingDartFinEquiv G hreg u
        ⟨(r0, true), by rw [dartSrc_true]; exact hr0fst⟩
    have hloopDart : dartAt G hreg u loopIndex = (r0, true) := by
      unfold loopIndex dartAt
      rw [Equiv.symm_apply_apply]
    let choices2 : Fin 2 → Fin d :=
      Fin.cons loopIndex (fun _ : Fin 1 => loopIndex)
    have hwalk2 : walkEnd G hreg 2 u choices2 = u := by
      simp [choices2, walkEnd, hloopDart, dartTgt_true, hr0snd]
    refine ⟨choices2, ?_, ?_⟩
    · simpa [hxu] using hwalk2
    · rw [mem_powerEdges G hreg 2]
      refine ⟨u, choices2, ?_⟩
      simp only [hwalk2, hxu]
  · have htarget :
        dartTgt G (dartAt G hreg u (choices 0)) = x := by
      simpa [walkEnd] using hwalk
    obtain ⟨e, he, hef, hes⟩ := hloops u
    have hmem : e ∈ occList G := by
      unfold occList
      exact Multiset.mem_toList.mpr he
    obtain ⟨r0, hr0⟩ := List.mem_iff_get.mp hmem
    have hr0fst : (occAt G r0).fst = u := by
      change ((occList G).get r0).fst = u
      rw [hr0]
      exact hef
    have hr0snd : (occAt G r0).snd = u := by
      change ((occList G).get r0).snd = u
      rw [hr0]
      exact hes
    let loopIndex : Fin d :=
      outgoingDartFinEquiv G hreg u
        ⟨(r0, true), by rw [dartSrc_true]; exact hr0fst⟩
    have hloopDart : dartAt G hreg u loopIndex = (r0, true) := by
      unfold loopIndex dartAt
      rw [Equiv.symm_apply_apply]
    let choices2 : Fin 2 → Fin d :=
      Fin.cons loopIndex (fun _ : Fin 1 => choices 0)
    have hwalk2 : walkEnd G hreg 2 u choices2 = x := by
      simp [choices2, walkEnd, hloopDart, dartTgt_true, hr0snd,
        htarget]
    refine ⟨choices2, hwalk2, ?_⟩
    rw [mem_powerEdges G hreg 2]
    refine ⟨u, choices2, ?_⟩
    simp only [hwalk2]

/-- On a regular graph with self-loops, a satisfying assignment of the two-step power that is the
restriction of a global assignment `σ` makes `σ` satisfy `G`. -/
theorem satisfies_of_power_satisfies_of_global_decode_of_has_self_loops
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops)
    (τ : Assignment V (BallAlphabet (S := S) d 2))
    (σ : Assignment V S)
    (hdecode : ∀ u : V, ∀ i : Fin (ballCap d 2),
      τ u i = σ (seat G hreg 2 u i))
    (hpow : (power G hreg 2).Satisfies τ) :
    G.Satisfies σ := by
  intro e he
  have hmem : e ∈ occList G := by
    unfold occList
    exact Multiset.mem_toList.mpr he
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hoc : occAt G r = e := hr
  obtain ⟨_choices, _hwalk, hepow⟩ :=
    exists_power_edge_covering_occurrence_of_has_self_loops G hreg hloops r
  have hfst : (occAt G r).fst ∈
      ballFinset G hreg 2 (occAt G r).fst ∪
        ballFinset G hreg 2 (occAt G r).snd := by
    exact Finset.mem_union_left _ (self_mem_ballFinset G hreg 2 _)
  have hsnd : (occAt G r).snd ∈
      ballFinset G hreg 2 (occAt G r).fst ∪
        ballFinset G hreg 2 (occAt G r).snd := by
    exact Finset.mem_union_right _ (self_mem_ballFinset G hreg 2 _)
  rw [← hoc]
  exact base_occurrence_satisfied_of_power_edge_of_global_decode G hreg 2 τ σ
    hdecode hpow hepow r hfst hsnd

theorem exists_power_edge_from_to_of_complete
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hcomplete : ∀ u v : V, ∃ e ∈ G.edges, e.fst = u ∧ e.snd = v)
    (u v : V) :
    ∃ choices : Fin 2 → Fin d,
      walkEnd G hreg 2 u choices = v ∧
      ({ fst := u, snd := v, rel := poweredRel G hreg 2 u v } :
        ConstraintEdge V (BallAlphabet (S := S) d 2)) ∈ powerEdges G hreg 2 := by
  have hloops : G.HasSelfLoops := by
    intro z
    obtain ⟨e, he, hef, hes⟩ := hcomplete z z
    exact ⟨e, he, hef, hes⟩
  obtain ⟨e, he, hef, hes⟩ := hcomplete u v
  have hmem : e ∈ occList G := by
    unfold occList
    exact Multiset.mem_toList.mpr he
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hrfst : (occAt G r).fst = u := by
    change ((occList G).get r).fst = u
    rw [hr]
    exact hef
  have hrsnd : (occAt G r).snd = v := by
    change ((occList G).get r).snd = v
    rw [hr]
    exact hes
  obtain ⟨choices, hwalk, hepow⟩ :=
    exists_power_edge_covering_occurrence_of_has_self_loops G hreg hloops r
  refine ⟨choices, ?_, ?_⟩
  · simpa [hrfst, hrsnd] using hwalk
  · simpa [hrfst, hrsnd] using hepow

/-- On a complete graph (an edge from every `u` to every `v`), every satisfying assignment of the
two-step power is the restriction of one global assignment. -/
theorem exists_global_decode_of_power_satisfies_of_complete
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hcomplete : ∀ u v : V, ∃ e ∈ G.edges, e.fst = u ∧ e.snd = v)
    (τ : Assignment V (BallAlphabet (S := S) d 2))
    (hpow : (power G hreg 2).Satisfies τ) :
    ∃ σ : Assignment V S, ∀ u : V, ∀ i : Fin (ballCap d 2),
      τ u i = σ (seat G hreg 2 u i) := by
  let readIndex : V → Fin (ballCap d 2) := fun x =>
    Classical.choose (seat_surjOn_ball G hreg 2 x (self_mem_ballFinset G hreg 2 x))
  have hreadIndex : ∀ x : V, seat G hreg 2 x (readIndex x) = x := by
    intro x
    exact Classical.choose_spec
      (seat_surjOn_ball G hreg 2 x (self_mem_ballFinset G hreg 2 x))
  let σ : Assignment V S := fun x => τ x (readIndex x)
  refine ⟨σ, ?_⟩
  intro u i
  let x : V := seat G hreg 2 u i
  obtain ⟨_choices, _hwalk, hepow⟩ :=
    exists_power_edge_from_to_of_complete G hreg hcomplete u x
  let ep : ConstraintEdge V (BallAlphabet (S := S) d 2) :=
    { fst := u, snd := x, rel := poweredRel G hreg 2 u x }
  have hep : ep ∈ (power G hreg 2).edges := by
    change ep ∈ powerEdges G hreg 2
    simpa [ep] using hepow
  have hepsat : SatisfiesEdge τ ep := hpow ep hep
  have hpowered : (τ u, τ x) ∈ poweredRel G hreg 2 u x := by
    simpa [ep, SatisfiesEdge] using hepsat
  obtain ⟨ω, hu, hx, _hlocal⟩ :=
    (mem_poweredRel G hreg 2 u x).mp hpowered
  have hreadx : seat G hreg 2 x (readIndex x) = x := hreadIndex x
  calc
    τ u i = ω (seat G hreg 2 u i) := hu i
    _ = ω x := by rfl
    _ = ω (seat G hreg 2 x (readIndex x)) := by rw [hreadx]
    _ = τ x (readIndex x) := (hx (readIndex x)).symm
    _ = σ (seat G hreg 2 u i) := by rfl

theorem exists_global_decode_of_power_satisfies_of_ball_coverage
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hcover : ∀ u x : V, x ∈ ballFinset G hreg 2 u →
      ∃ choices : Fin 2 → Fin d,
        walkEnd G hreg 2 u choices = x ∧
        ({ fst := u, snd := x, rel := poweredRel G hreg 2 u x } :
          ConstraintEdge V (BallAlphabet (S := S) d 2)) ∈ powerEdges G hreg 2)
    (τ : Assignment V (BallAlphabet (S := S) d 2))
    (hpow : (power G hreg 2).Satisfies τ) :
    ∃ σ : Assignment V S, ∀ u : V, ∀ i : Fin (ballCap d 2),
      τ u i = σ (seat G hreg 2 u i) := by
  let readIndex : V → Fin (ballCap d 2) := fun x =>
    Classical.choose (seat_surjOn_ball G hreg 2 x (self_mem_ballFinset G hreg 2 x))
  have hreadIndex : ∀ x : V, seat G hreg 2 x (readIndex x) = x := by
    intro x
    exact Classical.choose_spec
      (seat_surjOn_ball G hreg 2 x (self_mem_ballFinset G hreg 2 x))
  let σ : Assignment V S := fun x => τ x (readIndex x)
  refine ⟨σ, ?_⟩
  intro u i
  let x : V := seat G hreg 2 u i
  obtain ⟨_choices, _hwalk, hepow⟩ :=
    hcover u x (seat_mem_ballFinset G hreg 2 u i)
  let ep : ConstraintEdge V (BallAlphabet (S := S) d 2) :=
    { fst := u, snd := x, rel := poweredRel G hreg 2 u x }
  have hep : ep ∈ (power G hreg 2).edges := by
    change ep ∈ powerEdges G hreg 2
    simpa [ep] using hepow
  have hepsat : SatisfiesEdge τ ep := hpow ep hep
  have hpowered : (τ u, τ x) ∈ poweredRel G hreg 2 u x := by
    simpa [ep, SatisfiesEdge] using hepsat
  obtain ⟨ω, hu, hx, _hlocal⟩ :=
    (mem_poweredRel G hreg 2 u x).mp hpowered
  have hreadx : seat G hreg 2 x (readIndex x) = x := hreadIndex x
  calc
    τ u i = ω (seat G hreg 2 u i) := hu i
    _ = ω x := by rfl
    _ = ω (seat G hreg 2 x (readIndex x)) := by rw [hreadx]
    _ = τ x (readIndex x) := (hx (readIndex x)).symm
    _ = σ (seat G hreg 2 u i) := by rfl

/-- The local step: on a complete regular graph, satisfiability of the two-step power implies
satisfiability of the graph. -/
theorem satisfiable_of_power_satisfiable_of_complete
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hcomplete : ∀ u v : V, ∃ e ∈ G.edges, e.fst = u ∧ e.snd = v)
    (hpower : (power G hreg 2).Satisfiable) :
    G.Satisfiable := by
  obtain ⟨τ, hτ⟩ := hpower
  obtain ⟨σ, hdecode⟩ :=
    exists_global_decode_of_power_satisfies_of_complete G hreg hcomplete τ hτ
  have hloops : G.HasSelfLoops := by
    intro z
    obtain ⟨e, he, hef, hes⟩ := hcomplete z z
    exact ⟨e, he, hef, hes⟩
  exact ⟨σ,
    satisfies_of_power_satisfies_of_global_decode_of_has_self_loops G hreg hloops
      τ σ hdecode hτ⟩

/-- The complete constraint graph on `V`: one edge for every ordered pair `(u, v)`, including
`u = v`, carrying the relation `rel u v`. -/
def completeCarrier
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (rel : V → V → Finset (S × S)) : ConstraintGraph V S where
  edges := (Finset.univ : Finset (V × V)).val.map fun p =>
    { fst := p.1, snd := p.2, rel := rel p.1 p.2 }

theorem completeCarrier_has_all_ordered_edges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (rel : V → V → Finset (S × S)) (u v : V) :
    ∃ e ∈ (completeCarrier rel).edges, e.fst = u ∧ e.snd = v := by
  refine ⟨{ fst := u, snd := v, rel := rel u v }, ?_, rfl, rfl⟩
  unfold completeCarrier
  exact Multiset.mem_map.mpr
    ⟨(u, v), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

theorem completeCarrier_numEdges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (rel : V → V → Finset (S × S)) :
    (completeCarrier rel).numEdges = Fintype.card V ^ 2 := by
  unfold completeCarrier numEdges
  rw [Multiset.card_map]
  simp [Fintype.card_prod, pow_two]

theorem completeCarrier_isRegular
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (rel : V → V → Finset (S × S)) :
    (completeCarrier rel).IsRegular (2 * Fintype.card V) := by
  intro v
  unfold completeCarrier degreeOn
  rw [Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
  change
    ((Finset.univ : Finset (V × V)).filter (fun p => p.1 = v)).card +
        ((Finset.univ : Finset (V × V)).filter (fun p => p.2 = v)).card =
      2 * Fintype.card V
  have hfst :
      ((Finset.univ : Finset (V × V)).filter (fun p => p.1 = v)).card =
        Fintype.card V := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    change (∑ x : V, ∑ y : V, if x = v then 1 else 0) = Fintype.card V
    calc
      (∑ x : V, ∑ y : V, if x = v then 1 else 0) =
          ∑ x : V, if x = v then Fintype.card V else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : x = v <;> simp [h]
      _ = Fintype.card V := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro b hb hne
          simp [hne]
        · intro hv
          exact absurd (Finset.mem_univ _) hv
  have hsnd :
      ((Finset.univ : Finset (V × V)).filter (fun p => p.2 = v)).card =
        Fintype.card V := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    change (∑ x : V, ∑ y : V, if y = v then 1 else 0) = Fintype.card V
    have hsum : (∑ y : V, if y = v then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro b hb hne
        simp [hne]
      · intro hv
        exact absurd (Finset.mem_univ _) hv
    calc
      (∑ x : V, ∑ y : V, if y = v then 1 else 0) =
          ∑ _x : V, 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hsum
      _ = Fintype.card V := by simp
  rw [hfst, hsnd]
  ring

theorem completeCarrier_size
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (rel : V → V → Finset (S × S)) :
    (completeCarrier rel).size = Fintype.card V + Fintype.card V ^ 2 := by
  unfold ConstraintGraph.size
  change Fintype.card V + (completeCarrier rel).numEdges =
    Fintype.card V + Fintype.card V ^ 2
  rw [completeCarrier_numEdges]

theorem completeCarrier_satisfies_iff
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (rel : V → V → Finset (S × S)) (σ : Assignment V S) :
    (completeCarrier rel).Satisfies σ ↔
      ∀ u v : V, (σ u, σ v) ∈ rel u v := by
  constructor
  · intro h u v
    have he :
        ({ fst := u, snd := v, rel := rel u v } : ConstraintEdge V S) ∈
          (completeCarrier rel).edges := by
      unfold completeCarrier
      exact Multiset.mem_map.mpr
        ⟨(u, v), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    simpa [SatisfiesEdge] using h _ he
  · intro h e he
    unfold completeCarrier at he
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp he
    simpa [SatisfiesEdge] using h p.1 p.2

theorem completeCarrier_fullRel_satisfiable
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S] :
    (completeCarrier (fun (_ : V) (_ : V) => fullRel S)).Satisfiable := by
  let σ : Assignment V S := fun _ => Classical.choice (inferInstance : Nonempty S)
  refine ⟨σ,
    (completeCarrier_satisfies_iff (fun (_ : V) (_ : V) => fullRel S) σ).mpr ?_⟩
  intro u v
  exact mem_fullRel _

/-- The relation that the completion of `G` puts on the pair `(u, v)`: the label pairs allowed by
every edge of `G` from `u` to `v`, and every pair when there is no such edge. -/
noncomputable def completeCarrierRel
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (u v : V) : Finset (S × S) :=
  (Finset.univ : Finset (S × S)).filter
    (fun p => ∀ e ∈ G.edges, e.fst = u → e.snd = v → p ∈ e.rel)

theorem completeCarrierRel_eq_fullRel_of_no_edge
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (u v : V)
    (h : ¬ ∃ e ∈ G.edges, e.fst = u ∧ e.snd = v) :
    completeCarrierRel G u v = fullRel S := by
  classical
  ext p
  constructor
  · intro _
    exact mem_fullRel _
  · intro _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro e he hfst hsnd
    exact (h ⟨e, he, hfst, hsnd⟩).elim

theorem satisfies_iff_completeCarrier_completion
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (σ : Assignment V S) :
    G.Satisfies σ ↔
      (completeCarrier (completeCarrierRel G)).Satisfies σ := by
  rw [completeCarrier_satisfies_iff]
  constructor
  · intro h u v
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro e he hfst hsnd
    have heSat := h e he
    simpa [hfst, hsnd, SatisfiesEdge] using heSat
  · intro h e he
    have hp := h e.fst e.snd
    have hp' := Finset.mem_filter.mp hp
    simpa [SatisfiesEdge] using hp'.2 e he rfl rfl

/-- `G` and its completion `completeCarrier (completeCarrierRel G)` have the same satisfying
assignments, so one is satisfiable iff the other is. -/
theorem completeCarrier_completion_satisfiable_iff
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) :
    G.Satisfiable ↔
      (completeCarrier (completeCarrierRel G)).Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (satisfies_iff_completeCarrier_completion G σ).mp hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (satisfies_iff_completeCarrier_completion G σ).mpr hσ⟩

/-- The vertices of `G` that are an endpoint of at least one edge. -/
def supportVertices
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) : Finset V := by
  classical
  exact (Finset.univ : Finset V).filter
    (fun x => ∃ e ∈ G.edges, e.fst = x ∨ e.snd = x)

/-! ### The constant local support bound

For one occurrence, every supported vertex is one of the two endpoint `X` blocks or one
of the three edge-local blocks.  The occurrence index and the source endpoints are fixed
throughout this local gadget, so the resulting model depends only on the source alphabet.
-/

/-- A type indexing the vertices of one occurrence gadget: the encoding bits of the two endpoint
`X` blocks, followed by the long-code positions and the two kinds of answer variables of that
occurrence. It depends only on the source alphabet `S`. -/
abbrev occurrenceLocalVarModel (S : Type*) [Fintype S] :=
  (Fin (LongCode.nS S) ⊕ Fin (LongCode.nS S)) ⊕
    (LongCode.LongCodeInput (LongCode.sE S) ⊕
      (LongCode.BCoin (LongCode.sE S) ⊕
        (Fin (LongCode.sE S) × LongCode.LongCodeInput (LongCode.sE S))))

/-- The embedding of `occurrenceLocalVarModel S` into the gadget variables `LongCode.OccGVar G` of
the occurrence `r`. -/
def occurrenceLocalVarMap
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (r : Occ G) :
    occurrenceLocalVarModel S → LongCode.OccGVar G
  | Sum.inl (Sum.inl i) => LongCode.OccGVar.X (LongCode.occEdge G r).fst i
  | Sum.inl (Sum.inr i) => LongCode.OccGVar.X (LongCode.occEdge G r).snd i
  | Sum.inr (Sum.inl f) => LongCode.OccGVar.L r f
  | Sum.inr (Sum.inr (Sum.inl c)) => LongCode.OccGVar.ZT r c
  | Sum.inr (Sum.inr (Sum.inr p)) => LongCode.OccGVar.ZP r p

theorem occurrenceGadget_edge_endpoints_mem_localVarImage
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G)
    {e : ConstraintEdge (LongCode.OccGVar G) (Fin 8)}
    (he : e ∈ (LongCode.occGadgetGraph G r).edges) :
    e.fst ∈ (Finset.univ : Finset (occurrenceLocalVarModel S)).image
        (occurrenceLocalVarMap G r) ∧
      e.snd ∈ (Finset.univ : Finset (occurrenceLocalVarModel S)).image
        (occurrenceLocalVarMap G r) := by
  simp only [LongCode.occGadgetGraph, Multiset.mem_add] at he
  rcases he with (he | he) | he
  · rw [LongCode.occTEdges, Multiset.mem_map] at he
    obtain ⟨⟨c, j⟩, _, rfl⟩ := he
    fin_cases j
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (LongCode.rep (LongCode.psiE (LongCode.occEdge G r).rel) (LongCode.bLoc c 0))),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (LongCode.rep (LongCode.psiE (LongCode.occEdge G r).rel) (LongCode.bLoc c 1))),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inl c)), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (LongCode.rep (LongCode.psiE (LongCode.occEdge G r).rel) (LongCode.bLoc c 2))),
            Finset.mem_univ _, ?_⟩
        rfl
  · rw [LongCode.occPEdges, Multiset.mem_map] at he
    obtain ⟨⟨⟨i, f⟩, j⟩, _, rfl⟩ := he
    fin_cases j
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (LongCode.rep (LongCode.psiE (LongCode.occEdge G r).rel) f)),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
        rfl
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inl
              (LongCode.rep (LongCode.psiE (LongCode.occEdge G r).rel)
                (LongCode.addBasis i f))),
            Finset.mem_univ _, ?_⟩
        rfl
    · constructor
      · refine Finset.mem_image.mpr
          ⟨Sum.inr (Sum.inr (Sum.inr (i, f))), Finset.mem_univ _, ?_⟩
        rfl
      · rcases h : finSumFinEquiv.symm i with k | k
        · refine Finset.mem_image.mpr
            ⟨Sum.inl (Sum.inl k), Finset.mem_univ _, ?_⟩
          simp [LongCode.occPEdge, LongCode.occXVar, h, occurrenceLocalVarMap]
        · refine Finset.mem_image.mpr
            ⟨Sum.inl (Sum.inr k), Finset.mem_univ _, ?_⟩
          simp [LongCode.occPEdge, LongCode.occXVar, h, occurrenceLocalVarMap]
  · simp only [Multiset.mem_singleton] at he
    subst e
    constructor <;>
      refine Finset.mem_image.mpr
        ⟨Sum.inl (Sum.inl ⟨0, ?_⟩), Finset.mem_univ _, ?_⟩
    · have hcard := Fintype.card_pos (α := S)
      unfold LongCode.nS
      omega
    · simp [LongCode.occWEdge, occurrenceLocalVarMap]
    · have hcard := Fintype.card_pos (α := S)
      unfold LongCode.nS
      omega
    · simp [LongCode.occWEdge, occurrenceLocalVarMap]

theorem occurrenceGadget_support_mem_localVarImage
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {x : LongCode.OccGVar G}
    (hx : x ∈ supportVertices (LongCode.occGadgetGraph G r)) :
    x ∈ (Finset.univ : Finset (occurrenceLocalVarModel S)).image
      (occurrenceLocalVarMap G r) := by
  unfold supportVertices at hx
  obtain ⟨_, ⟨e, he, hxe⟩⟩ := Finset.mem_filter.mp hx
  rcases hxe with hxe | hxe
  · subst x
    exact (occurrenceGadget_edge_endpoints_mem_localVarImage G r he).1
  · subst x
    exact (occurrenceGadget_edge_endpoints_mem_localVarImage G r he).2

/-- One occurrence gadget has at most `Fintype.card (occurrenceLocalVarModel S)` supported
vertices, a bound independent of `G`. -/
theorem occurrenceGadget_support_card_le_localVarModel_card
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) :
    (supportVertices (LongCode.occGadgetGraph G r)).card ≤
      Fintype.card (occurrenceLocalVarModel S) := by
  calc
    (supportVertices (LongCode.occGadgetGraph G r)).card ≤
        ((Finset.univ : Finset (occurrenceLocalVarModel S)).image
          (occurrenceLocalVarMap G r)).card := by
      apply Finset.card_le_card
      intro x hx
      exact occurrenceGadget_support_mem_localVarImage G r hx
    _ ≤ (Finset.univ : Finset (occurrenceLocalVarModel S)).card :=
      Finset.card_image_le
    _ = Fintype.card (occurrenceLocalVarModel S) := Finset.card_univ

/-- The completion of `G` restricted to its support: one edge for every ordered pair of supported
vertices, carrying `completeCarrierRel G`. -/
def supportCompleteCarrier
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) : ConstraintGraph V S where
  edges := ((supportVertices G).product (supportVertices G)).val.map fun p =>
    { fst := p.1, snd := p.2, rel := completeCarrierRel G p.1 p.2 }

theorem mem_supportVertices_fst
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (e : ConstraintEdge V S) (he : e ∈ G.edges) :
    e.fst ∈ supportVertices G := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨e, he, ?_⟩
  exact Or.inl rfl

theorem mem_supportVertices_snd
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (e : ConstraintEdge V S) (he : e ∈ G.edges) :
    e.snd ∈ supportVertices G := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨e, he, ?_⟩
  exact Or.inr rfl

theorem supportCompleteCarrier_has_all_support_edges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {u v : V}
    (hu : u ∈ supportVertices G) (hv : v ∈ supportVertices G) :
    ∃ e ∈ (supportCompleteCarrier G).edges, e.fst = u ∧ e.snd = v := by
  refine ⟨{ fst := u, snd := v, rel := completeCarrierRel G u v }, ?_, rfl, rfl⟩
  unfold supportCompleteCarrier
  exact Multiset.mem_map.mpr
    ⟨(u, v), Finset.mem_val.mpr (Finset.mem_product.mpr ⟨hu, hv⟩), rfl⟩

theorem supportCompleteCarrier_numEdges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) :
    (supportCompleteCarrier G).numEdges = (supportVertices G).card ^ 2 := by
  unfold supportCompleteCarrier numEdges
  rw [Multiset.card_map]
  simp [pow_two]

theorem supportCompleteCarrier_satisfies_iff
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (σ : Assignment V S) :
    G.Satisfies σ ↔ (supportCompleteCarrier G).Satisfies σ := by
  constructor
  · intro h e he
    unfold supportCompleteCarrier at he
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp he
    have hrel :
        (σ p.1, σ p.2) ∈ completeCarrierRel G p.1 p.2 := by
      unfold completeCarrierRel
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro e he hfst hsnd
      have heSat := h e he
      simpa [hfst, hsnd, SatisfiesEdge] using heSat
    simpa [SatisfiesEdge] using hrel
  · intro h e he
    have hfst := mem_supportVertices_fst G e he
    have hsnd := mem_supportVertices_snd G e he
    have hp : (e.fst, e.snd) ∈
        (supportVertices G).product (supportVertices G) :=
      Finset.mem_product.mpr ⟨hfst, hsnd⟩
    have hecomp :
        ({ fst := e.fst, snd := e.snd,
            rel := completeCarrierRel G e.fst e.snd } : ConstraintEdge V S) ∈
          (supportCompleteCarrier G).edges := by
      unfold supportCompleteCarrier
      exact Multiset.mem_map.mpr
        ⟨(e.fst, e.snd), Finset.mem_val.mpr hp, rfl⟩
    have hsat := h _ hecomp
    have hpair : (σ e.fst, σ e.snd) ∈ completeCarrierRel G e.fst e.snd := by
      simpa [SatisfiesEdge] using hsat
    have hpair' := Finset.mem_filter.mp hpair
    simpa [SatisfiesEdge] using hpair'.2 e he rfl rfl

/-- The composition of `G` with the assignment testers `test`, each tester replaced by its
support-restricted completion `supportCompleteCarrier`. -/
def supportCompleteComposeWith
    {V S V' S0 : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0]
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) : ConstraintGraph V' S0 :=
  composeWith (fun e => supportCompleteCarrier (test e)) G

theorem mem_supportCompleteComposeWith_edges
    {V S V' S0 : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0]
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) {f : ConstraintEdge V' S0} :
    f ∈ (supportCompleteComposeWith test G).edges ↔
      ∃ e ∈ G.edges, f ∈ (supportCompleteCarrier (test e)).edges := by
  simp [supportCompleteComposeWith, composeWith, Multiset.mem_bind]

/-- Replacing each tester by its support-restricted completion does not change the satisfying
assignments of the composed graph. -/
theorem supportCompleteComposeWith_satisfies_iff
    {V S V' S0 : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0]
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) (σ : Assignment V' S0) :
    (composeWith test G).Satisfies σ ↔
      (supportCompleteComposeWith test G).Satisfies σ := by
  constructor
  · intro h f hf
    rw [mem_supportCompleteComposeWith_edges] at hf
    obtain ⟨e, he, hfe⟩ := hf
    have htest : (test e).Satisfies σ := by
      intro g hg
      apply h
      unfold composeWith
      rw [Multiset.mem_bind]
      exact ⟨e, he, hg⟩
    exact (supportCompleteCarrier_satisfies_iff (test e) σ).mp htest f hfe
  · intro h f hf
    unfold composeWith at hf
    rw [Multiset.mem_bind] at hf
    obtain ⟨e, he, hfe⟩ := hf
    have hcomplete : (supportCompleteCarrier (test e)).Satisfies σ := by
      intro g hg
      apply h
      rw [mem_supportCompleteComposeWith_edges]
      exact ⟨e, he, hg⟩
    exact (supportCompleteCarrier_satisfies_iff (test e) σ).mpr hcomplete f hfe

theorem supportCompleteComposeWith_numEdges
    {V S V' S0 : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0]
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) :
    (supportCompleteComposeWith test G).numEdges =
      (G.edges.map (fun e => (supportVertices (test e)).card ^ 2)).sum := by
  unfold supportCompleteComposeWith composeWith ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  have hmap :
      G.edges.map (Multiset.card ∘ fun e => (supportCompleteCarrier (test e)).edges) =
        G.edges.map (fun e => (supportVertices (test e)).card ^ 2) := by
    apply Multiset.map_congr rfl
    intro e _
    exact supportCompleteCarrier_numEdges (test e)
  rw [hmap]

/-- If every tester has exactly `K` supported vertices, the completed composition has
`K ^ 2 * G.numEdges` edges. -/
theorem supportCompleteComposeWith_numEdges_of_uniform_support
    {V S V' S0 : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0]
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) (K : ℕ)
    (hK : ∀ e ∈ G.edges, (supportVertices (test e)).card = K) :
    (supportCompleteComposeWith test G).numEdges = K ^ 2 * G.numEdges := by
  have hsum :
      ∀ (es : Multiset (ConstraintEdge V S)),
        (∀ e ∈ es, (supportVertices (test e)).card = K) →
          (es.map (fun e => (supportVertices (test e)).card ^ 2)).sum =
            K ^ 2 * es.card := by
    intro es
    induction es using Multiset.induction_on with
    | empty =>
        intro _
        simp
    | @cons e es ih =>
        intro h
        have he : (supportVertices (test e)).card = K := h e (by simp)
        have htail : ∀ x ∈ es, (supportVertices (test x)).card = K := by
          intro x hx
          exact h x (by simp [hx])
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        rw [he, ih htail]
        ring
  rw [supportCompleteComposeWith_numEdges]
  unfold ConstraintGraph.numEdges
  exact hsum G.edges hK

theorem mem_ballFinset_of_ordered_edge
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (B : ConstraintGraph V S) {d : ℕ} (hreg : B.IsRegular d)
    {u v : V}
    (hedge : ∃ e ∈ B.edges, e.fst = u ∧ e.snd = v) :
    v ∈ ballFinset B hreg 2 u := by
  classical
  obtain ⟨e, he, hefst, hesnd⟩ := hedge
  have hmem : e ∈ occList B := by
    unfold occList
    exact Multiset.mem_toList.mpr he
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hrfst : (occAt B r).fst = u := by
    change ((occList B).get r).fst = u
    rw [hr, hefst]
  have hrsnd : (occAt B r).snd = v := by
    change ((occList B).get r).snd = v
    rw [hr, hesnd]
  have hsrc : dartSrc B (r, true) = u := by
    rw [dartSrc_true]
    exact hrfst
  let i : Fin d :=
    outgoingDartFinEquiv B hreg u ⟨(r, true), hsrc⟩
  have hdart : dartAt B hreg u i = (r, true) := by
    unfold i dartAt
    rw [Equiv.symm_apply_apply]
  rw [mem_ballFinset]
  refine ⟨1, by simp [ballRadius], (fun _ => i), ?_⟩
  simp [walkEnd, hdart, dartTgt_true, hrsnd]

theorem supportComplete_endpoints_in_ball
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (B H : ConstraintGraph V S) {d : ℕ} (hreg : B.IsRegular d)
    (hsub : ∀ f, f ∈ (supportCompleteCarrier H).edges → f ∈ B.edges)
    {u : V} (hu : u ∈ supportVertices H)
    {e : ConstraintEdge V S} (he : e ∈ H.edges) :
    e.fst ∈ ballFinset B hreg 2 u ∧ e.snd ∈ ballFinset B hreg 2 u := by
  have hfst : e.fst ∈ supportVertices H := mem_supportVertices_fst H e he
  have hsnd : e.snd ∈ supportVertices H := mem_supportVertices_snd H e he
  constructor
  · obtain ⟨f, hf, hffst, hfsnd⟩ :=
      supportCompleteCarrier_has_all_support_edges H hu hfst
    exact mem_ballFinset_of_ordered_edge B hreg
      ⟨f, hsub f hf, hffst, hfsnd⟩
  · obtain ⟨f, hf, hffst, hfsnd⟩ :=
      supportCompleteCarrier_has_all_support_edges H hu hsnd
    exact mem_ballFinset_of_ordered_edge B hreg
      ⟨f, hsub f hf, hffst, hfsnd⟩

theorem supportCompleteComposeWith_gadget_endpoints_in_ball
    {V S V' S0 : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    [Fintype V'] [DecidableEq V'] [Fintype S0] [DecidableEq S0]
    (test : ConstraintEdge V S → ConstraintGraph V' S0)
    (G : ConstraintGraph V S) {e : ConstraintEdge V S} (he : e ∈ G.edges)
    {d : ℕ}
    (hreg : (supportCompleteComposeWith test G).IsRegular d)
    {u : V'} (hu : u ∈ supportVertices (test e))
    {f : ConstraintEdge V' S0} (hf : f ∈ (test e).edges) :
    f.fst ∈ ballFinset (supportCompleteComposeWith test G) hreg 2 u ∧
      f.snd ∈ ballFinset (supportCompleteComposeWith test G) hreg 2 u := by
  apply supportComplete_endpoints_in_ball
    (supportCompleteComposeWith test G) (test e) hreg
  intro g hg
  rw [mem_supportCompleteComposeWith_edges]
  exact ⟨e, he, hg⟩
  · exact hu
  · exact hf

/-- The union over the edge occurrences `r` of `G` of the support-restricted completions of the
occurrence gadgets `LongCode.occGadgetGraph G r`, on the full gadget variable type. -/
def occurrenceSupportCompleteCompose
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    ConstraintGraph (LongCode.OccGVar G) (Fin 8) where
  edges :=
    (Finset.univ : Finset (Occ G)).val.bind
      (fun r => (supportCompleteCarrier (LongCode.occGadgetGraph G r)).edges)

theorem mem_occurrenceSupportCompleteCompose_edges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {f : ConstraintEdge (LongCode.OccGVar G) (Fin 8)} :
    f ∈ (occurrenceSupportCompleteCompose G).edges ↔
      ∃ r : Occ G,
        f ∈ (supportCompleteCarrier (LongCode.occGadgetGraph G r)).edges := by
  simp [occurrenceSupportCompleteCompose, Multiset.mem_bind]

theorem occurrenceSupportCompleteCompose_numEdges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    (occurrenceSupportCompleteCompose G).numEdges =
      ((Finset.univ : Finset (Occ G)).val.map
        (fun r => (supportVertices (LongCode.occGadgetGraph G r)).card ^ 2)).sum := by
  unfold occurrenceSupportCompleteCompose ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  have hmap :
      (Finset.univ : Finset (Occ G)).val.map
          (Multiset.card ∘
            fun r => (supportCompleteCarrier (LongCode.occGadgetGraph G r)).edges) =
        (Finset.univ : Finset (Occ G)).val.map
          (fun r => (supportVertices (LongCode.occGadgetGraph G r)).card ^ 2) := by
    apply Multiset.map_congr rfl
    intro r _
    exact supportCompleteCarrier_numEdges (LongCode.occGadgetGraph G r)
  rw [hmap]

theorem occurrenceSupportCompleteCompose_gadget_endpoints_in_ball
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg : (occurrenceSupportCompleteCompose G).IsRegular d)
    {u : LongCode.OccGVar G}
    (hu : u ∈ supportVertices (LongCode.occGadgetGraph G r))
    {f : ConstraintEdge (LongCode.OccGVar G) (Fin 8)}
    (hf : f ∈ (LongCode.occGadgetGraph G r).edges) :
    f.fst ∈ ballFinset (occurrenceSupportCompleteCompose G) hreg 2 u ∧
      f.snd ∈ ballFinset (occurrenceSupportCompleteCompose G) hreg 2 u := by
  apply supportComplete_endpoints_in_ball
    (occurrenceSupportCompleteCompose G) (LongCode.occGadgetGraph G r) hreg
  intro g hg
  rw [mem_occurrenceSupportCompleteCompose_edges]
  exact ⟨r, hg⟩
  · exact hu
  · exact hf

/-! ### The support-restricted occurrence composition of the paper

`LongCode.OccGVar G` contains local coordinates that no gadget uses (for example, an arbitrary
`L r f` need not be a representative queried by the gadget). The vertex set of the composed graph
in the appendix is the union of the gadget supports, so the powering graph is built on the
following subtype.
-/

/-- The gadget variables used by at least one occurrence gadget. -/
def occurrenceSupport
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) : Finset (LongCode.OccGVar G) := by
  classical
  exact Finset.univ.filter
    (fun x => ∃ r : Occ G,
      x ∈ supportVertices (LongCode.occGadgetGraph G r))

/-- The vertex type of the support-restricted composition: the gadget variables in
`occurrenceSupport G`. -/
abbrev occurrenceSupportVertex
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :=
  {x : LongCode.OccGVar G // x ∈ occurrenceSupport G}

/-- The vertices of `occurrenceSupportVertex G` that lie in the support of the gadget of the
occurrence `r`. -/
abbrev occurrenceLocalVertex
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) :=
  {x : occurrenceSupportVertex G //
    x.1 ∈ supportVertices (LongCode.occGadgetGraph G r)}

/-- `occurrenceLocalVertex G r` is equivalent to the support of the gadget of `r`, viewed inside
`LongCode.OccGVar G`. -/
def occurrenceLocalVertexEquiv
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) :
    occurrenceLocalVertex G r ≃
      {x : LongCode.OccGVar G //
        x ∈ supportVertices (LongCode.occGadgetGraph G r)} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x :=
    ⟨⟨x.1, by
        unfold occurrenceSupport
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨r, x.2⟩⟩⟩, x.2⟩
  left_inv x := rfl
  right_inv x := rfl

theorem occurrenceLocalVertex_card_le_localVarModel_card
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) :
    (Finset.univ : Finset (occurrenceLocalVertex G r)).card ≤
      Fintype.card (occurrenceLocalVarModel S) := by
  rw [Finset.card_univ]
  calc
    Fintype.card (occurrenceLocalVertex G r) =
        Fintype.card {x : LongCode.OccGVar G //
          x ∈ supportVertices (LongCode.occGadgetGraph G r)} :=
      Fintype.card_congr (occurrenceLocalVertexEquiv G r)
    _ = (supportVertices (LongCode.occGadgetGraph G r)).card := by
      simp
    _ ≤ Fintype.card (occurrenceLocalVarModel S) :=
      occurrenceGadget_support_card_le_localVarModel_card G r

/-- The completed gadget of the occurrence `r` on the support-restricted vertex type: one edge for
every ordered pair of vertices in the support of the gadget of `r`, carrying
`completeCarrierRel` of that gadget. -/
def occurrenceSupportCompletedGadget
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) :
    ConstraintGraph (occurrenceSupportVertex G) (Fin 8) where
  edges :=
    ((Finset.univ : Finset (occurrenceLocalVertex G r)).product
      (Finset.univ : Finset (occurrenceLocalVertex G r))).val.map
      (fun p =>
        { fst := p.1.1, snd := p.2.1,
          rel := completeCarrierRel (LongCode.occGadgetGraph G r) p.1.1.1 p.2.1.1 })

/-- The support-restricted occurrence composition: the union over all edge occurrences `r` of `G`
of `occurrenceSupportCompletedGadget G r`. -/
def occurrenceSupportRestrictedCompleteCompose
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    ConstraintGraph (occurrenceSupportVertex G) (Fin 8) where
  edges :=
    (Finset.univ : Finset (Occ G)).val.bind
      (fun r => (occurrenceSupportCompletedGadget G r).edges)

/-! ### Even-copy regularization by full-relation self-loops

The occurrence union has constant local support but need not be regular globally: shared `X`
vertices can occur in several source-edge gadgets.  The following normalization duplicates every
existing edge and fills each vertex's remaining incidence with full-relation loops.  Duplication
makes all degrees even, so loop padding reaches one common incidence degree without changing any
original constraint.
-/

/-- The maximum incidence degree of a vertex of `G`. -/
def mryMaxDegree
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) : ℕ :=
  (Finset.univ : Finset V).sup (fun v => G.degreeOn v)

/-- The self-loops added by `mryRegularize`: `mryMaxDegree G - G.degreeOn v + 1` full-relation
loops at each vertex `v`. -/
def mryLoopPadding
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) : Multiset (ConstraintEdge V S) :=
  (Finset.univ : Finset V).val.bind (fun v =>
    Multiset.replicate (mryMaxDegree G - G.degreeOn v + 1)
      ({ fst := v, snd := v, rel := fullRel S } : ConstraintEdge V S))

/-- The regularization of `G`: every edge taken twice, plus the loops of `mryLoopPadding G`. Each
loop adds `2` to the incidence degree, so the result is `2 * (mryMaxDegree G + 1)`-regular
(`mryRegularize_isRegular`). -/
def mryRegularize
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) : ConstraintGraph V S where
  edges := G.edges + G.edges + mryLoopPadding G

theorem mryLoopPadding_fst_card
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (v : V) :
    ((mryLoopPadding G).filter (fun e => e.fst = v)).card =
      mryMaxDegree G - G.degreeOn v + 1 := by
  classical
  unfold mryLoopPadding
  rw [Multiset.filter_bind, Multiset.card_bind]
  simp only [Function.comp_apply]
  have hfilter (x : V) :
      (Multiset.filter (fun e : ConstraintEdge V S => e.fst = v)
        (Multiset.replicate (mryMaxDegree G - G.degreeOn x + 1)
          ({ fst := x, snd := x, rel := fullRel S }))).card =
        if x = v then mryMaxDegree G - G.degreeOn x + 1 else 0 := by
    by_cases h : x = v
    · subst x
      have hself :
          Multiset.filter (fun e : ConstraintEdge V S => e.fst = v)
              (Multiset.replicate (mryMaxDegree G - G.degreeOn v + 1)
                ({ fst := v, snd := v, rel := fullRel S })) =
            Multiset.replicate (mryMaxDegree G - G.degreeOn v + 1)
              ({ fst := v, snd := v, rel := fullRel S }) := by
        rw [Multiset.filter_eq_self]
        intro e he
        rcases Multiset.mem_replicate.mp he with ⟨_, rfl⟩
        rfl
      rw [hself, Multiset.card_replicate]
      simp
    · have hnil :
          Multiset.filter (fun e : ConstraintEdge V S => e.fst = v)
              (Multiset.replicate (mryMaxDegree G - G.degreeOn x + 1)
                ({ fst := x, snd := x, rel := fullRel S })) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro e he
        rcases Multiset.mem_replicate.mp he with ⟨_, rfl⟩
        exact h
      rw [hnil]
      simp [h]
  have hmap :
      (Finset.univ : Finset V).val.map
          (fun x =>
            (Multiset.filter (fun e : ConstraintEdge V S => e.fst = v)
              (Multiset.replicate (mryMaxDegree G - G.degreeOn x + 1)
                ({ fst := x, snd := x, rel := fullRel S }))).card) =
        (Finset.univ : Finset V).val.map
          (fun x => if x = v then mryMaxDegree G - G.degreeOn x + 1 else 0) := by
    apply Multiset.map_congr rfl
    intro x hx
    exact hfilter x
  rw [hmap]
  rw [show ((Finset.univ : Finset V).val.map
      (fun x => if x = v then mryMaxDegree G - G.degreeOn x + 1 else 0)).sum =
      ∑ x : V, (if x = v then mryMaxDegree G - G.degreeOn x + 1 else 0) from rfl]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b hb hne
    simp [hne]
  · intro hv
    exact absurd (Finset.mem_univ _) hv

theorem mryLoopPadding_snd_filter_eq_fst_filter
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (v : V) :
    (mryLoopPadding G).filter (fun e => e.snd = v) =
      (mryLoopPadding G).filter (fun e => e.fst = v) := by
  classical
  unfold mryLoopPadding
  rw [Multiset.filter_bind, Multiset.filter_bind]
  apply Multiset.bind_congr
  intro x hx
  apply Multiset.filter_congr
  intro e he
  rcases Multiset.mem_replicate.mp he with ⟨_, rfl⟩
  simp

theorem mryLoopPadding_snd_card
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (v : V) :
    ((mryLoopPadding G).filter (fun e => e.snd = v)).card =
      mryMaxDegree G - G.degreeOn v + 1 := by
  rw [mryLoopPadding_snd_filter_eq_fst_filter]
  exact mryLoopPadding_fst_card G v

theorem mryRegularize_isRegular
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) :
    (mryRegularize G).IsRegular (2 * (mryMaxDegree G + 1)) := by
  intro v
  have hdeg : G.degreeOn v ≤ mryMaxDegree G :=
    Finset.le_sup (Finset.mem_univ _)
  unfold ConstraintGraph.degreeOn at hdeg
  unfold mryRegularize ConstraintGraph.degreeOn
  simp only [Multiset.filter_add, Multiset.card_add]
  rw [mryLoopPadding_fst_card G v, mryLoopPadding_snd_card G v]
  unfold ConstraintGraph.degreeOn
  omega

theorem mryRegularize_hasSelfLoops
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) :
    (mryRegularize G).HasSelfLoops := by
  intro v
  refine ⟨{ fst := v, snd := v, rel := fullRel S }, ?_, rfl, rfl⟩
  unfold mryRegularize
  rw [Multiset.mem_add]
  refine Or.inr ?_
  unfold mryLoopPadding
  rw [Multiset.mem_bind]
  refine ⟨v, Finset.mem_val.mpr (Finset.mem_univ _), ?_⟩
  exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩

theorem mryRegularize_original_mem
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {e : ConstraintEdge V S} (he : e ∈ G.edges) :
    e ∈ (mryRegularize G).edges := by
  unfold mryRegularize
  rw [Multiset.mem_add]
  apply Or.inl
  rw [Multiset.mem_add]
  exact Or.inl he

theorem mryLoopPadding_numEdges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) :
    (mryLoopPadding G).card =
      ∑ v : V, (mryMaxDegree G - G.degreeOn v + 1) := by
  unfold mryLoopPadding
  rw [Multiset.card_bind]
  simp only [Function.comp_apply, Multiset.card_replicate]
  rfl

theorem mryRegularize_numEdges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) :
    (mryRegularize G).numEdges =
      2 * G.numEdges + ∑ v : V, (mryMaxDegree G - G.degreeOn v + 1) := by
  unfold mryRegularize ConstraintGraph.numEdges
  rw [Multiset.card_add, Multiset.card_add, mryLoopPadding_numEdges]
  omega

theorem mryLoopPadding_satisfiesEdge
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (σ : Assignment V S)
    {e : ConstraintEdge V S} (he : e ∈ mryLoopPadding G) :
    SatisfiesEdge σ e := by
  unfold mryLoopPadding at he
  rw [Multiset.mem_bind] at he
  obtain ⟨v, hv, he⟩ := he
  obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp he
  simp [SatisfiesEdge]

theorem mryRegularize_unsatCount
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (σ : Assignment V S) :
    (mryRegularize G).unsatCount σ = 2 * G.unsatCount σ := by
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges mryRegularize
  have hpad :
      (mryLoopPadding G).filter (fun e => ¬ SatisfiesEdge σ e) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro e he
    exact not_not.mpr (mryLoopPadding_satisfiesEdge G σ he)
  simp only [Multiset.filter_add, hpad, Multiset.card_add, Multiset.card_zero]
  omega

theorem mryRegularize_unsatFracOn_le
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (σ : Assignment V S) :
    (mryRegularize G).unsatFracOn σ ≤ G.unsatFracOn σ := by
  unfold ConstraintGraph.unsatFracOn
  rw [mryRegularize_unsatCount, mryRegularize_numEdges]
  by_cases hE : G.numEdges = 0
  · have hGedges : G.edges = 0 := Multiset.card_eq_zero.mp hE
    have hU : G.unsatCount σ = 0 := by
      unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges
      rw [hGedges]
      simp
    simp [hE, hU]
  · have hEpos : 0 < G.numEdges := Nat.pos_of_ne_zero hE
    have hdenpos : (0 : ℝ) < (2 * G.numEdges : ℝ) := by
      positivity
    have hnum : (0 : ℝ) ≤ (2 * G.unsatCount σ : ℝ) := by
      positivity
    push_cast
    have hsum_nonneg :
        0 ≤ ∑ v : V, (((mryMaxDegree G - G.degreeOn v : ℕ) : ℝ) + 1) := by
      exact Finset.sum_nonneg (fun v _ => by positivity)
    calc
      (2 * (G.unsatCount σ : ℝ)) /
            (2 * (G.numEdges : ℝ) +
              (∑ v : V, (((mryMaxDegree G - G.degreeOn v : ℕ) : ℝ) + 1))) ≤
          (2 * (G.unsatCount σ : ℝ)) / (2 * (G.numEdges : ℝ)) := by
        apply div_le_div_of_nonneg_left hnum hdenpos
        exact le_add_of_nonneg_right hsum_nonneg
      _ = (G.unsatCount σ : ℝ) / (G.numEdges : ℝ) := by
        ring

/-- Regularization does not increase the `UNSAT` value. -/
theorem mryRegularize_UNSAT_le
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    (mryRegularize G).UNSAT ≤ G.UNSAT := by
  obtain ⟨σ, hσ⟩ := G.exists_unsatFracOn_eq_UNSAT
  calc
    (mryRegularize G).UNSAT ≤ (mryRegularize G).unsatFracOn σ :=
      UNSAT_le _ σ
    _ ≤ G.unsatFracOn σ := mryRegularize_unsatFracOn_le G σ
    _ = G.UNSAT := hσ

theorem mryRegularize_satisfies_iff
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (σ : Assignment V S) :
    G.Satisfies σ ↔ (mryRegularize G).Satisfies σ := by
  constructor
  · intro h e he
    unfold mryRegularize at he
    rcases Multiset.mem_add.mp he with he | he
    · rcases Multiset.mem_add.mp he with he | he
      · exact h e he
      · exact h e he
    · exact mryLoopPadding_satisfiesEdge G σ he
  · intro h e he
    exact h e (mryRegularize_original_mem G he)

theorem mryRegularize_satisfiable_iff
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) :
    G.Satisfiable ↔ (mryRegularize G).Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (mryRegularize_satisfies_iff G σ).mp hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (mryRegularize_satisfies_iff G σ).mpr hσ⟩

/-- The regularized support-restricted occurrence composition, the graph that is powered in the
contrived example. -/
abbrev occurrenceSupportRegularizedCompleteCompose
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    ConstraintGraph (occurrenceSupportVertex G) (Fin 8) :=
  mryRegularize (occurrenceSupportRestrictedCompleteCompose G)

theorem occurrenceSupportRegularizedCompleteCompose_isRegular
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    (occurrenceSupportRegularizedCompleteCompose G).IsRegular
      (2 * (mryMaxDegree (occurrenceSupportRestrictedCompleteCompose G) + 1)) :=
  mryRegularize_isRegular (occurrenceSupportRestrictedCompleteCompose G)

theorem occurrenceSupportRegularizedCompleteCompose_hasSelfLoops
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    (occurrenceSupportRegularizedCompleteCompose G).HasSelfLoops :=
  mryRegularize_hasSelfLoops (occurrenceSupportRestrictedCompleteCompose G)

theorem occurrenceSupportRegularizedCompleteCompose_satisfiable_iff
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    (occurrenceSupportRestrictedCompleteCompose G).Satisfiable ↔
      (occurrenceSupportRegularizedCompleteCompose G).Satisfiable :=
  mryRegularize_satisfiable_iff (occurrenceSupportRestrictedCompleteCompose G)

theorem occurrenceSupportCompletedGadget_has_all_local_edges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G)
    (x y : occurrenceLocalVertex G r) :
    ∃ e ∈ (occurrenceSupportCompletedGadget G r).edges,
      e.fst = x.1 ∧ e.snd = y.1 := by
  let e : ConstraintEdge (occurrenceSupportVertex G) (Fin 8) :=
    { fst := x.1, snd := y.1,
      rel := completeCarrierRel (LongCode.occGadgetGraph G r) x.1.1 y.1.1 }
  refine ⟨e, ?_, rfl, rfl⟩
  unfold occurrenceSupportCompletedGadget e
  exact Multiset.mem_map.mpr
    ⟨(x, y),
      Finset.mem_val.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
      rfl⟩

theorem occurrenceSupportVertex_covered
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (u : occurrenceSupportVertex G) :
    ∃ r : Occ G, ∃ x : occurrenceLocalVertex G r, x.1 = u := by
  have hu := u.property
  change u.1 ∈ Finset.univ.filter
    (fun x => ∃ r : Occ G,
      x ∈ supportVertices (LongCode.occGadgetGraph G r)) at hu
  obtain ⟨_, huFiltered⟩ := Finset.mem_filter.mp hu
  rcases huFiltered with ⟨r, hr⟩
  exact ⟨r, ⟨u, hr⟩, rfl⟩

theorem mem_occurrenceSupportRestrictedCompleteCompose_edges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S)
    {f : ConstraintEdge (occurrenceSupportVertex G) (Fin 8)} :
    f ∈ (occurrenceSupportRestrictedCompleteCompose G).edges ↔
      ∃ r : Occ G, f ∈ (occurrenceSupportCompletedGadget G r).edges := by
  simp [occurrenceSupportRestrictedCompleteCompose, Multiset.mem_bind]

theorem mem_occurrenceSupportRegularizedCompleteCompose_of_local_edge
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G)
    {f : ConstraintEdge (occurrenceSupportVertex G) (Fin 8)}
    (hf : f ∈ (occurrenceSupportCompletedGadget G r).edges) :
    f ∈ (occurrenceSupportRegularizedCompleteCompose G).edges := by
  apply mryRegularize_original_mem
    (occurrenceSupportRestrictedCompleteCompose G)
  rw [mem_occurrenceSupportRestrictedCompleteCompose_edges]
  exact ⟨r, hf⟩

theorem occurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg : (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (x : occurrenceLocalVertex G r)
    {f : ConstraintEdge (occurrenceSupportVertex G) (Fin 8)}
    (hf : f ∈ (occurrenceSupportCompletedGadget G r).edges) :
    f.fst ∈ ballFinset (occurrenceSupportRegularizedCompleteCompose G) hreg 2 x.1 ∧
      f.snd ∈ ballFinset (occurrenceSupportRegularizedCompleteCompose G) hreg 2 x.1 := by
  unfold occurrenceSupportCompletedGadget at hf
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hf
  constructor
  · obtain ⟨g, hg, hgfst, hgsnd⟩ :=
      occurrenceSupportCompletedGadget_has_all_local_edges G r x p.1
    exact mem_ballFinset_of_ordered_edge
      (occurrenceSupportRegularizedCompleteCompose G) hreg
      ⟨g, mem_occurrenceSupportRegularizedCompleteCompose_of_local_edge G r hg,
        hgfst, hgsnd⟩
  · obtain ⟨g, hg, hgfst, hgsnd⟩ :=
      occurrenceSupportCompletedGadget_has_all_local_edges G r x p.2
    exact mem_ballFinset_of_ordered_edge
      (occurrenceSupportRegularizedCompleteCompose G) hreg
      ⟨g, mem_occurrenceSupportRegularizedCompleteCompose_of_local_edge G r hg,
        hgfst, hgsnd⟩

theorem occurrenceSupportCompletedGadget_numEdges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) :
    (occurrenceSupportCompletedGadget G r).numEdges =
      (Finset.univ : Finset (occurrenceLocalVertex G r)).card ^ 2 := by
  unfold occurrenceSupportCompletedGadget ConstraintGraph.numEdges
  rw [Multiset.card_map]
  simp [pow_two]

theorem occurrenceSupportRestrictedCompleteCompose_numEdges
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    (occurrenceSupportRestrictedCompleteCompose G).numEdges =
      ((Finset.univ : Finset (Occ G)).val.map
        (fun r => (Finset.univ : Finset (occurrenceLocalVertex G r)).card ^ 2)).sum := by
  unfold occurrenceSupportRestrictedCompleteCompose ConstraintGraph.numEdges
  rw [Multiset.card_bind]
  have hmap :
      (Finset.univ : Finset (Occ G)).val.map
          (Multiset.card ∘ fun r =>
            (occurrenceSupportCompletedGadget G r).edges) =
        (Finset.univ : Finset (Occ G)).val.map
          (fun r => (Finset.univ : Finset (occurrenceLocalVertex G r)).card ^ 2) := by
    apply Multiset.map_congr rfl
    intro r _
    exact occurrenceSupportCompletedGadget_numEdges G r
  rw [hmap]

theorem occurrenceSupportRestrictedCompleteCompose_degreeOn_le
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S)
    (u : occurrenceSupportVertex G) :
    (occurrenceSupportRestrictedCompleteCompose G).degreeOn u ≤
      2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 *
        Fintype.card {r : Occ G //
          u.1 ∈ supportVertices (LongCode.occGadgetGraph G r)} := by
  classical
  let K : ℕ := Fintype.card (occurrenceLocalVarModel S)
  let P : Occ G → Prop :=
    fun r => u.1 ∈ supportVertices (LongCode.occGadgetGraph G r)
  have hfilter_fst (r : Occ G) :
      ((occurrenceSupportCompletedGadget G r).edges.filter
        (fun e => e.fst = u)).card ≤
        if P r then K ^ 2 else 0 := by
    by_cases hr : P r
    · rw [ite_eq_left hr]
      calc
        ((occurrenceSupportCompletedGadget G r).edges.filter
            (fun e => e.fst = u)).card ≤
            (occurrenceSupportCompletedGadget G r).numEdges := by
              exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ = (Finset.univ : Finset (occurrenceLocalVertex G r)).card ^ 2 :=
          occurrenceSupportCompletedGadget_numEdges G r
        _ ≤ K ^ 2 := by
          apply Nat.pow_le_pow_left
          exact occurrenceLocalVertex_card_le_localVarModel_card G r
    · rw [ite_eq_right hr]
      have hnil :
          (occurrenceSupportCompletedGadget G r).edges.filter
              (fun e => e.fst = u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro e he
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp he
        intro hfst
        have hfst' : (p.1.1 : LongCode.OccGVar G) = u.1 :=
          congrArg Subtype.val hfst
        exact hr (by simpa [P, hfst'] using p.1.2)
      rw [hnil]
      simp
  have hfilter_snd (r : Occ G) :
      ((occurrenceSupportCompletedGadget G r).edges.filter
        (fun e => e.snd = u)).card ≤
        if P r then K ^ 2 else 0 := by
    by_cases hr : P r
    · rw [ite_eq_left hr]
      calc
        ((occurrenceSupportCompletedGadget G r).edges.filter
            (fun e => e.snd = u)).card ≤
            (occurrenceSupportCompletedGadget G r).numEdges := by
              exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ = (Finset.univ : Finset (occurrenceLocalVertex G r)).card ^ 2 :=
          occurrenceSupportCompletedGadget_numEdges G r
        _ ≤ K ^ 2 := by
          apply Nat.pow_le_pow_left
          exact occurrenceLocalVertex_card_le_localVarModel_card G r
    · rw [ite_eq_right hr]
      have hnil :
          (occurrenceSupportCompletedGadget G r).edges.filter
              (fun e => e.snd = u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro e he
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp he
        intro hsnd
        have hsnd' : (p.2.1 : LongCode.OccGVar G) = u.1 :=
          congrArg Subtype.val hsnd
        exact hr (by simpa [P, hsnd'] using p.2.2)
      rw [hnil]
      simp
  have hsum :
      (∑ r : Occ G, if P r then K ^ 2 else 0) =
        K ^ 2 * Fintype.card {r : Occ G // P r} := by
    have hsum' :
        K ^ 2 * Fintype.card {r : Occ G // P r} =
          ∑ r : Occ G, if P r then K ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      simp [Fintype.card_subtype]
      ring
    exact hsum'.symm
  unfold occurrenceSupportRestrictedCompleteCompose ConstraintGraph.degreeOn
  rw [Multiset.filter_bind, Multiset.card_bind]
  rw [Multiset.filter_bind, Multiset.card_bind]
  change (∑ r : Occ G,
      ((occurrenceSupportCompletedGadget G r).edges.filter
        (fun e => e.fst = u)).card) +
      ∑ r : Occ G,
        ((occurrenceSupportCompletedGadget G r).edges.filter
          (fun e => e.snd = u)).card ≤ _
  calc
    _ ≤ (∑ r : Occ G, if P r then K ^ 2 else 0) +
          ∑ r : Occ G, if P r then K ^ 2 else 0 := by
      exact add_le_add
        (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hfilter_fst r))
        (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hfilter_snd r))
    _ = 2 * K ^ 2 * Fintype.card {r : Occ G // P r} := by
      rw [hsum]
      ring
    _ = 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 *
        Fintype.card {r : Occ G //
          u.1 ∈ supportVertices (LongCode.occGadgetGraph G r)} := by
      rfl

theorem occurrenceSupport_occurrence_endpoint_count_le
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) (w : V) :
    Fintype.card {r : Occ G //
        (occAt G r).fst = w ∨ (occAt G r).snd = w} ≤
      G.degreeOn w := by
  classical
  rw [Fintype.card_subtype, Finset.filter_or]
  calc
    ((Finset.univ.filter (fun r : Occ G => (occAt G r).fst = w) ∪
        Finset.univ.filter (fun r : Occ G => (occAt G r).snd = w)).card) ≤
        (Finset.univ.filter (fun r : Occ G => (occAt G r).fst = w)).card +
          (Finset.univ.filter (fun r : Occ G => (occAt G r).snd = w)).card :=
      Finset.card_union_le _ _
    _ = Fintype.card {r : Occ G // (occAt G r).fst = w} +
        Fintype.card {r : Occ G // (occAt G r).snd = w} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    _ = Fintype.card
        ({r : Occ G // (occAt G r).fst = w} ⊕
          {r : Occ G // (occAt G r).snd = w}) := by
      rw [Fintype.card_sum]
    _ = Fintype.card (OutgoingDart G w) :=
      (Fintype.card_congr (outgoingDartEquiv G w)).symm
    _ = G.degreeOn w := card_outgoingDart G w

theorem occurrenceSupport_x_mem_endpoint
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) (w : V)
    (i : Fin (LongCode.nS S))
    (hx : LongCode.OccGVar.X w i ∈
      supportVertices (LongCode.occGadgetGraph G r)) :
    (occAt G r).fst = w ∨ (occAt G r).snd = w := by
  have himage := occurrenceGadget_support_mem_localVarImage G r hx
  obtain ⟨m, hm, hxm⟩ := Finset.mem_image.mp himage
  cases m with
  | inl m =>
      cases m with
      | inl i' =>
          simp [occurrenceLocalVarMap] at hxm
          exact Or.inl hxm.1
      | inr i' =>
          simp [occurrenceLocalVarMap] at hxm
          exact Or.inr hxm.1
  | inr m =>
      cases m with
      | inl f => simp [occurrenceLocalVarMap] at hxm
      | inr m =>
          cases m with
          | inl c => simp [occurrenceLocalVarMap] at hxm
          | inr p => simp [occurrenceLocalVarMap] at hxm

theorem occurrenceSupport_local_mem_same_occurrence
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {r r' : Occ G}
    {x : LongCode.OccGVar G}
    (hx : x ∈ supportVertices (LongCode.occGadgetGraph G r'))
    (hshape :
      (∃ f, x = LongCode.OccGVar.L r f) ∨
        (∃ c, x = LongCode.OccGVar.ZT r c) ∨
        (∃ p, x = LongCode.OccGVar.ZP r p)) :
    r' = r := by
  obtain ⟨m, hm, hxm⟩ :=
    Finset.mem_image.mp (occurrenceGadget_support_mem_localVarImage G r' hx)
  rcases hshape with ⟨f, rfl⟩ | ⟨c, rfl⟩ | ⟨p, rfl⟩
  · cases m with
    | inl m => cases m with
      | inl i => simp [occurrenceLocalVarMap] at hxm
      | inr i => simp [occurrenceLocalVarMap] at hxm
    | inr m => cases m with
      | inl f' =>
          simp [occurrenceLocalVarMap] at hxm
          exact hxm.1
      | inr m => cases m with
        | inl c => simp [occurrenceLocalVarMap] at hxm
        | inr p => simp [occurrenceLocalVarMap] at hxm
  · cases m with
    | inl m => cases m with
      | inl i => simp [occurrenceLocalVarMap] at hxm
      | inr i => simp [occurrenceLocalVarMap] at hxm
    | inr m => cases m with
      | inl f => simp [occurrenceLocalVarMap] at hxm
      | inr m => cases m with
        | inl c' =>
            simp [occurrenceLocalVarMap] at hxm
            exact hxm.1
        | inr p => simp [occurrenceLocalVarMap] at hxm
  · cases m with
    | inl m => cases m with
      | inl i => simp [occurrenceLocalVarMap] at hxm
      | inr i => simp [occurrenceLocalVarMap] at hxm
    | inr m => cases m with
      | inl f => simp [occurrenceLocalVarMap] at hxm
      | inr m => cases m with
        | inl c => simp [occurrenceLocalVarMap] at hxm
        | inr p' =>
            simp [occurrenceLocalVarMap] at hxm
            exact hxm.1

/-- If `G` is `D`-regular, the maximum degree of the support-restricted occurrence composition is
at most `2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1)`. -/
theorem occurrenceSupportRestrictedCompleteCompose_mryMaxDegree_le
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegular D) :
    mryMaxDegree (occurrenceSupportRestrictedCompleteCompose G) ≤
      2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) := by
  classical
  have hX (w : V) (i : Fin (LongCode.nS S)) :
      Fintype.card {r : Occ G // LongCode.OccGVar.X w i ∈
          supportVertices (LongCode.occGadgetGraph G r)} ≤ G.degreeOn w := by
    rw [Fintype.card_subtype]
    calc
      (Finset.univ.filter (fun r : Occ G =>
          LongCode.OccGVar.X w i ∈ supportVertices (LongCode.occGadgetGraph G r))).card ≤
          Fintype.card {r : Occ G //
            (occAt G r).fst = w ∨ (occAt G r).snd = w} := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          occurrenceSupport_x_mem_endpoint G r w i (Finset.mem_filter.mp hr).2⟩
      _ ≤ G.degreeOn w := occurrenceSupport_occurrence_endpoint_count_le G w
  have hLocal {r : Occ G} {x : LongCode.OccGVar G}
      (hshape :
        (∃ f, x = LongCode.OccGVar.L r f) ∨
          (∃ c, x = LongCode.OccGVar.ZT r c) ∨
          (∃ p, x = LongCode.OccGVar.ZP r p)) :
      Fintype.card {r' : Occ G // x ∈
          supportVertices (LongCode.occGadgetGraph G r')} ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro a b
    apply Subtype.ext
    exact (occurrenceSupport_local_mem_same_occurrence G a.2 hshape).trans
      (occurrenceSupport_local_mem_same_occurrence G b.2 hshape).symm
  unfold mryMaxDegree
  apply Finset.sup_le
  intro u hu
  have hdeg := occurrenceSupportRestrictedCompleteCompose_degreeOn_le G u
  rcases u with ⟨x, hx⟩
  cases x with
  | X w i =>
      calc
        (occurrenceSupportRestrictedCompleteCompose G).degreeOn
            ⟨LongCode.OccGVar.X w i, hx⟩ ≤
            2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r : Occ G // LongCode.OccGVar.X w i ∈
                supportVertices (LongCode.occGadgetGraph G r)} := hdeg
        _ ≤ 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * G.degreeOn w := by
          exact Nat.mul_le_mul_left _ (hX w i)
        _ = 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * D := by
          rw [hreg w]
        _ ≤ 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          exact Nat.mul_le_mul_left _ (Nat.le_add_right D 1)
  | L r f =>
      calc
        (occurrenceSupportRestrictedCompleteCompose G).degreeOn
            ⟨LongCode.OccGVar.L r f, hx⟩ ≤
            2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // LongCode.OccGVar.L r f ∈
                supportVertices (LongCode.occGadgetGraph G r')} := hdeg
        _ ≤ 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * 1 := by
          exact Nat.mul_le_mul_left _
            (hLocal (r := r) (x := LongCode.OccGVar.L r f) (Or.inl ⟨f, rfl⟩))
        _ ≤ 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          apply Nat.mul_le_mul_left
          omega
  | ZT r c =>
      calc
        (occurrenceSupportRestrictedCompleteCompose G).degreeOn
            ⟨LongCode.OccGVar.ZT r c, hx⟩ ≤
            2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // LongCode.OccGVar.ZT r c ∈
                supportVertices (LongCode.occGadgetGraph G r')} := hdeg
        _ ≤ 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * 1 := by
          exact Nat.mul_le_mul_left _
            (hLocal (r := r) (x := LongCode.OccGVar.ZT r c)
              (Or.inr (Or.inl ⟨c, rfl⟩)))
        _ ≤ 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          apply Nat.mul_le_mul_left
          omega
  | ZP r p =>
      calc
        (occurrenceSupportRestrictedCompleteCompose G).degreeOn
            ⟨LongCode.OccGVar.ZP r p, hx⟩ ≤
            2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 *
              Fintype.card {r' : Occ G // LongCode.OccGVar.ZP r p ∈
                supportVertices (LongCode.occGadgetGraph G r')} := hdeg
        _ ≤ 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * 1 := by
          exact Nat.mul_le_mul_left _
            (hLocal (r := r) (x := LongCode.OccGVar.ZP r p)
              (Or.inr (Or.inr ⟨p, rfl⟩)))
        _ ≤ 2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) := by
          apply Nat.mul_le_mul_left
          omega

theorem occurrenceSupportRestrictedCompleteCompose_gadget_endpoints_in_ball
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg : (occurrenceSupportRestrictedCompleteCompose G).IsRegular d)
    (x : occurrenceLocalVertex G r)
    {f : ConstraintEdge (occurrenceSupportVertex G) (Fin 8)}
    (hf : f ∈ (occurrenceSupportCompletedGadget G r).edges) :
    f.fst ∈ ballFinset (occurrenceSupportRestrictedCompleteCompose G) hreg 2 x.1 ∧
      f.snd ∈ ballFinset (occurrenceSupportRestrictedCompleteCompose G) hreg 2 x.1 := by
  have hsub : ∀ g, g ∈ (occurrenceSupportCompletedGadget G r).edges →
      g ∈ (occurrenceSupportRestrictedCompleteCompose G).edges := by
    intro g hg
    rw [mem_occurrenceSupportRestrictedCompleteCompose_edges]
    exact ⟨r, hg⟩
  unfold occurrenceSupportCompletedGadget at hf
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hf
  constructor
  · obtain ⟨g, hg, hgfst, hgsnd⟩ :=
      occurrenceSupportCompletedGadget_has_all_local_edges G r x p.1
    exact mem_ballFinset_of_ordered_edge
      (occurrenceSupportRestrictedCompleteCompose G) hreg
      ⟨g, hsub g hg, hgfst, hgsnd⟩
  · obtain ⟨g, hg, hgfst, hgsnd⟩ :=
      occurrenceSupportCompletedGadget_has_all_local_edges G r x p.2
    exact mem_ballFinset_of_ordered_edge
      (occurrenceSupportRestrictedCompleteCompose G) hreg
      ⟨g, hsub g hg, hgfst, hgsnd⟩

/-- Restrict an assignment of the gadget variables to the support-restricted vertex type. -/
def occurrenceSupportRestrictAssignment
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S)
    (σ : Assignment (LongCode.OccGVar G) (Fin 8)) :
    Assignment (occurrenceSupportVertex G) (Fin 8) :=
  fun x => σ x.1

/-- Extend an assignment of the support-restricted vertex type to all gadget variables, by `0`
outside the support. -/
def occurrenceSupportExtendAssignment
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S)
    (τ : Assignment (occurrenceSupportVertex G) (Fin 8)) :
    Assignment (LongCode.OccGVar G) (Fin 8) :=
  fun x => if h : x ∈ occurrenceSupport G then τ ⟨x, h⟩ else 0

theorem occurrenceSupportCompletedGadget_satisfies_of_raw
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G)
    (σ : Assignment (LongCode.OccGVar G) (Fin 8))
    (hsat : (LongCode.occGadgetGraph G r).Satisfies σ) :
    (occurrenceSupportCompletedGadget G r).Satisfies
      (occurrenceSupportRestrictAssignment G σ) := by
  intro c hc
  unfold occurrenceSupportCompletedGadget at hc
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hc
  have hrel :
      (σ p.1.1.1, σ p.2.1.1) ∈
        completeCarrierRel (LongCode.occGadgetGraph G r) p.1.1.1 p.2.1.1 := by
    unfold completeCarrierRel
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro e he hfst hsnd
    have heSat := hsat e he
    simpa [SatisfiesEdge, hfst, hsnd] using heSat
  simpa [SatisfiesEdge, occurrenceSupportRestrictAssignment] using hrel

theorem occurrenceSupportRaw_satisfies_of_completed
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G)
    (τ : Assignment (occurrenceSupportVertex G) (Fin 8))
    (hsat : (occurrenceSupportCompletedGadget G r).Satisfies τ) :
    (LongCode.occGadgetGraph G r).Satisfies
      (occurrenceSupportExtendAssignment G τ) := by
  intro e he
  have hfst := mem_supportVertices_fst (LongCode.occGadgetGraph G r) e he
  have hsnd := mem_supportVertices_snd (LongCode.occGadgetGraph G r) e he
  have hglobalfst : e.fst ∈ occurrenceSupport G := by
    unfold occurrenceSupport
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨r, hfst⟩⟩
  have hglobalsnd : e.snd ∈ occurrenceSupport G := by
    unfold occurrenceSupport
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, ⟨r, hsnd⟩⟩
  let xf : occurrenceLocalVertex G r :=
    ⟨⟨e.fst, hglobalfst⟩, hfst⟩
  let xs : occurrenceLocalVertex G r :=
    ⟨⟨e.snd, hglobalsnd⟩, hsnd⟩
  have hecomp :
      ({ fst := xf.1, snd := xs.1,
          rel := completeCarrierRel (LongCode.occGadgetGraph G r) e.fst e.snd } :
        ConstraintEdge (occurrenceSupportVertex G) (Fin 8)) ∈
      (occurrenceSupportCompletedGadget G r).edges := by
    unfold occurrenceSupportCompletedGadget
    exact Multiset.mem_map.mpr
      ⟨(xf, xs),
        Finset.mem_val.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩),
        rfl⟩
  have hpair :
      (τ xf.1, τ xs.1) ∈
        completeCarrierRel (LongCode.occGadgetGraph G r) e.fst e.snd := by
    simpa [SatisfiesEdge] using hsat _ hecomp
  have hpairFiltered := Finset.mem_filter.mp hpair
  simpa [SatisfiesEdge, occurrenceSupportExtendAssignment, hglobalfst, hglobalsnd,
    xf, xs] using hpairFiltered.2 e he rfl rfl

theorem occurrenceSupportCompletedGadget_satisfiable_iff
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) :
    (LongCode.occGadgetGraph G r).Satisfiable ↔
      (occurrenceSupportCompletedGadget G r).Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨occurrenceSupportRestrictAssignment G σ,
      occurrenceSupportCompletedGadget_satisfies_of_raw G r σ hσ⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨occurrenceSupportExtendAssignment G τ,
      occurrenceSupportRaw_satisfies_of_completed G r τ hτ⟩

theorem occurrenceGadget_satisfies_implies_decoded_edge_satisfies
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G)
    (σ : Assignment (LongCode.OccGVar G) (Fin 8))
    (hsat : (LongCode.occGadgetGraph G r).Satisfies σ) :
    SatisfiesEdge (LongCode.occDecodeVal G σ) (LongCode.occEdge G r) := by
  let c := LongCode.appendixBStrongSoundnessConstant LongCode.fkn_FirstTwoLevels
  have hc : 0 < c :=
    LongCode.appendixBStrongSoundnessConstant_pos LongCode.fkn_FirstTwoLevels
  have hsound :
      ∀ (ψ : LongCode.LongCodeInput (LongCode.sE S))
        (σ : Fin (LongCode.sE S) → Bool)
        (A : LongCode.LongCodeWord (LongCode.sE S)),
        LongCode.Folded ψ A → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
          (∀ a : Fin (LongCode.sE S) → Bool, ψ a = true →
            δ ≤ LongCode.rdistBits σ a) →
          min (c / 8) (δ / 4) ≤
            LongCode.modifiedRejectProb
              (LongCode.ConcreteAppendixBTest (LongCode.sE S)) σ A :=
    LongCode.concrete_modifiedReject_lb_full_explicit
      (s := LongCode.sE S) LongCode.fkn_FirstTwoLevels
  by_contra hfail
  have hbound := LongCode.occGadget_reject_lb hsound G σ r hfail
  have hzero : (LongCode.occGadgetGraph G r).unsatCount σ = 0 :=
    (satisfies_iff_unsatCount_eq_zero _ σ).mp hsat
  rw [hzero] at hbound
  have hpos : 0 <
      LongCode.betaS (S := S) c *
        (LongCode.gadgetEdgesCount (S := S) : ℝ) :=
    mul_pos (LongCode.betaS_pos (S := S) hc)
      (by exact_mod_cast LongCode.gadgetEdgesCount_pos (S := S))
  exact (not_lt_of_ge hbound) (by simpa using hpos)

/-! ### Assignment-level Step 3 rejection exposure

The powered relation can contain labels other than the labels supplied by a fixed
super-label assignment.  Consequently, a bad center does not make the relation
empty; it makes every edge carrying that center's assigned label reject. -/

/-- The center `u` is valid for the powered assignment `τ`: its ball label `τ u` is the restriction,
via `seat`, of an assignment `ω` that satisfies every edge occurrence with both endpoints in the
radius-2 ball of `u`. -/
def poweredCenterValid
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (τ : Assignment V (BallAlphabet (S := S) d 2)) (u : V) : Prop :=
  ∃ ω : Assignment V S,
    (∀ i, τ u i = ω (seat G hreg 2 u i)) ∧
      onBallSatisfies G hreg 2 u u ω

/-- A ball index at which `x` is seated in its own radius-2 ball (chosen; one exists since `x` lies
in its ball). -/
noncomputable def poweredReadIndex
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (x : V) : Fin (ballCap d 2) :=
  Classical.choose (seat_surjOn_ball G hreg 2 x (self_mem_ballFinset G hreg 2 x))

theorem poweredReadIndex_seat
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (x : V) :
    seat G hreg 2 x (poweredReadIndex G hreg x) = x :=
  Classical.choose_spec
    (seat_surjOn_ball G hreg 2 x (self_mem_ballFinset G hreg 2 x))

/-- The base assignment read off a powered assignment `τ`: the value at `x` is the entry of the ball
label `τ x` at the index `poweredReadIndex` where `x` sits in its own ball. -/
noncomputable def poweredReadAssignment
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (τ : Assignment V (BallAlphabet (S := S) d 2)) : Assignment V S :=
  fun x => τ x (poweredReadIndex G hreg x)

theorem poweredAssignment_agrees_with_readAssignment
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (τ : Assignment V (BallAlphabet (S := S) d 2))
    {u x : V} (i : Fin (ballCap d 2))
    (hseat : seat G hreg 2 u i = x)
    (hrel : (τ u, τ x) ∈ poweredRel G hreg 2 u x) :
    τ u i = poweredReadAssignment G hreg τ x := by
  obtain ⟨ω, hu, hx, _hlocal⟩ :=
    (mem_poweredRel G hreg 2 u x).mp hrel
  have hreadx : seat G hreg 2 x (poweredReadIndex G hreg x) = x :=
    poweredReadIndex_seat G hreg x
  calc
    τ u i = ω (seat G hreg 2 u i) := hu i
    _ = ω x := by rw [hseat]
    _ = ω (seat G hreg 2 x (poweredReadIndex G hreg x)) := by rw [hreadx]
    _ = τ x (poweredReadIndex G hreg x) := (hx _).symm
    _ = poweredReadAssignment G hreg τ x := by
      rfl

/-- If the center `u` is not valid for `τ`, every powered edge out of `u` rejects `τ`. -/
theorem poweredAssignment_rejects_of_not_centerValid
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (τ : Assignment V (BallAlphabet (S := S) d 2)) (u v : V)
    (hbad : ¬ poweredCenterValid G hreg τ u) :
    (τ u, τ v) ∉ poweredRel G hreg 2 u v := by
  intro hpowered
  obtain ⟨ω, hu, hv, hlocal⟩ :=
    (mem_poweredRel G hreg 2 u v).mp hpowered
  apply hbad
  refine ⟨ω, hu, ?_⟩
  intro r hfst hsnd
  have hfst' : (occAt G r).fst ∈ ballFinset G hreg 2 u := by
    rcases Finset.mem_union.mp hfst with h | h <;> exact h
  have hsnd' : (occAt G r).snd ∈ ballFinset G hreg 2 u := by
    rcases Finset.mem_union.mp hsnd with h | h <;> exact h
  exact hlocal r (Finset.mem_union_left _ hfst') (Finset.mem_union_left _ hsnd')

theorem occurrenceCenterValid_yields_local_source_witness
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : occurrenceLocalVertex G r)
    (hvalid :
      poweredCenterValid (occurrenceSupportRegularizedCompleteCompose G)
        hreg τ x.1) :
    ∃ σ : Assignment (LongCode.OccGVar G) (Fin 8),
      (LongCode.occGadgetGraph G r).Satisfies σ ∧
        SatisfiesEdge (LongCode.occDecodeVal G σ) (LongCode.occEdge G r) := by
  obtain ⟨ω, hpin, hlocal⟩ := hvalid
  have hcomp :
      (occurrenceSupportCompletedGadget G r).Satisfies ω := by
    intro e he
    have heR :
        e ∈ (occurrenceSupportRegularizedCompleteCompose G).edges :=
      mem_occurrenceSupportRegularizedCompleteCompose_of_local_edge G r he
    have hmem :
        e ∈ occList (occurrenceSupportRegularizedCompleteCompose G) := by
      unfold occList
      exact Multiset.mem_toList.mpr heR
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
    have hoc :
        occAt (occurrenceSupportRegularizedCompleteCompose G) q = e := hq
    have hball :=
      occurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    have hfst :
        (occAt (occurrenceSupportRegularizedCompleteCompose G) q).fst ∈
          ballFinset (occurrenceSupportRegularizedCompleteCompose G) hreg 2 x.1 := by
      rw [hoc]
      exact hball.1
    have hsnd :
        (occAt (occurrenceSupportRegularizedCompleteCompose G) q).snd ∈
          ballFinset (occurrenceSupportRegularizedCompleteCompose G) hreg 2 x.1 := by
      rw [hoc]
      exact hball.2
    have hsat := hlocal q
      (Finset.mem_union_left _ hfst) (Finset.mem_union_left _ hsnd)
    simpa [hoc] using hsat
  have hraw :
      (LongCode.occGadgetGraph G r).Satisfies
        (occurrenceSupportExtendAssignment G ω) :=
    occurrenceSupportRaw_satisfies_of_completed G r ω hcomp
  refine ⟨occurrenceSupportExtendAssignment G ω, hraw, ?_⟩
  exact occurrenceGadget_satisfies_implies_decoded_edge_satisfies G r
    (occurrenceSupportExtendAssignment G ω) hraw

theorem occurrenceAcceptedCenter_yields_source_edge_satisfies
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : occurrenceLocalVertex G r)
    (haccept : ∀ y : occurrenceLocalVertex G r,
      (τ x.1, τ y.1) ∈
        poweredRel (occurrenceSupportRegularizedCompleteCompose G)
          hreg 2 x.1 y.1) :
    SatisfiesEdge
      (LongCode.occDecodeVal G
        (occurrenceSupportExtendAssignment G
          (poweredReadAssignment
            (occurrenceSupportRegularizedCompleteCompose G) hreg τ)))
      (LongCode.occEdge G r) := by
  let R := occurrenceSupportRegularizedCompleteCompose G
  let σ : Assignment (occurrenceSupportVertex G) (Fin 8) :=
    poweredReadAssignment R hreg τ
  have hcomp :
      (occurrenceSupportCompletedGadget G r).Satisfies σ := by
    intro e he
    have heball :=
      occurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    unfold occurrenceSupportCompletedGadget at he
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp he
    obtain ⟨ifst, hifst⟩ := seat_surjOn_ball R hreg 2 x.1 heball.1
    obtain ⟨isnd, hisnd⟩ := seat_surjOn_ball R hreg 2 x.1 heball.2
    have hrel_fst :
        (τ x.1, τ p.1.1) ∈ poweredRel R hreg 2 x.1 p.1.1 :=
      haccept p.1
    have hrel_snd :
        (τ x.1, τ p.2.1) ∈ poweredRel R hreg 2 x.1 p.2.1 :=
      haccept p.2
    have hagreefst :=
      poweredAssignment_agrees_with_readAssignment
        R hreg τ ifst hifst hrel_fst
    have hagreesnd :=
      poweredAssignment_agrees_with_readAssignment
        R hreg τ isnd hisnd hrel_snd
    obtain ⟨ω, hpin, _hpin_p, hlocal⟩ :=
      (mem_poweredRel R hreg 2 x.1 p.1.1).mp hrel_fst
    have hωfst : ω p.1.1 = σ p.1.1 := by
      calc
        ω p.1.1 = ω (seat R hreg 2 x.1 ifst) := by rw [hifst]
        _ = τ x.1 ifst := (hpin ifst).symm
        _ = σ p.1.1 := by simpa [σ] using hagreefst
    have hωsnd : ω p.2.1 = σ p.2.1 := by
      calc
        ω p.2.1 = ω (seat R hreg 2 x.1 isnd) := by rw [hisnd]
        _ = τ x.1 isnd := (hpin isnd).symm
        _ = σ p.2.1 := by simpa [σ] using hagreesnd
    let eR : ConstraintEdge (occurrenceSupportVertex G) (Fin 8) :=
      { fst := p.1.1, snd := p.2.1,
        rel := completeCarrierRel (LongCode.occGadgetGraph G r)
          p.1.1.1 p.2.1.1 }
    have heR : eR ∈
        (occurrenceSupportRegularizedCompleteCompose G).edges := by
      apply mem_occurrenceSupportRegularizedCompleteCompose_of_local_edge G r
      unfold occurrenceSupportCompletedGadget
      exact Multiset.mem_map.mpr ⟨p, hp, rfl⟩
    have hmem : eR ∈ occList R := by
      unfold occList
      exact Multiset.mem_toList.mpr heR
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
    have hoc : occAt R q = eR := hq
    have hsatω : SatisfiesEdge ω eR := by
      have hqfst : (occAt R q).fst ∈ ballFinset R hreg 2 x.1 := by
        rw [hoc]
        exact heball.1
      have hqsnd : (occAt R q).snd ∈ ballFinset R hreg 2 x.1 := by
        rw [hoc]
        exact heball.2
      simpa [hoc] using hlocal q
        (Finset.mem_union_left _ hqfst)
        (Finset.mem_union_left _ hqsnd)
    change SatisfiesEdge σ eR
    unfold SatisfiesEdge at hsatω ⊢
    rw [← hωfst, ← hωsnd]
    exact hsatω
  have hraw :
      (LongCode.occGadgetGraph G r).Satisfies
        (occurrenceSupportExtendAssignment G σ) :=
    occurrenceSupportRaw_satisfies_of_completed G r σ hcomp
  exact occurrenceGadget_satisfies_implies_decoded_edge_satisfies G r
    (occurrenceSupportExtendAssignment G σ) hraw

set_option maxHeartbeats 800000 in
theorem exists_rejected_power_edge_of_unsatisfied_source_occurrence
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : occurrenceLocalVertex G r)
    (hfail :
      ¬ SatisfiesEdge
        (LongCode.occDecodeVal G
          (occurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (occurrenceSupportRegularizedCompleteCompose G) hreg τ)))
        (LongCode.occEdge G r)) :
    ∃ y : occurrenceLocalVertex G r, ∃ choices : Fin 2 → Fin d,
      (τ x.1, τ y.1) ∉
        poweredRel (occurrenceSupportRegularizedCompleteCompose G) hreg 2
          x.1 y.1 ∧
      walkEnd (occurrenceSupportRegularizedCompleteCompose G) hreg 2
          x.1 choices = y.1 ∧
      ({fst := x.1, snd := y.1,
          rel := poweredRel (occurrenceSupportRegularizedCompleteCompose G) hreg 2
            x.1 y.1} :
        ConstraintEdge (occurrenceSupportVertex G)
          (BallAlphabet (S := Fin 8) d 2)) ∈
        powerEdges (occurrenceSupportRegularizedCompleteCompose G) hreg 2 := by
  let R := occurrenceSupportRegularizedCompleteCompose G
  have hnotall : ¬ ∀ y : occurrenceLocalVertex G r,
      (τ x.1, τ y.1) ∈ poweredRel R hreg 2 x.1 y.1 := by
    intro hall
    exact hfail (occurrenceAcceptedCenter_yields_source_edge_satisfies
      G r hreg τ x (by simpa [R] using hall))
  obtain ⟨y, hy⟩ := not_forall.mp hnotall
  have hyball : y.1 ∈ ballFinset R hreg 2 x.1 := by
    obtain ⟨e, he, _hfst, hsnd⟩ :=
      occurrenceSupportCompletedGadget_has_all_local_edges G r x y
    have hball :=
      occurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
        G r hreg x he
    rw [hsnd] at hball
    exact hball.2
  obtain ⟨choices, hwalk, hepow⟩ :=
    exists_power_edge_from_to_of_ball_of_has_self_loops
      R hreg (occurrenceSupportRegularizedCompleteCompose_hasSelfLoops G)
      x.1 y.1 hyball
  refine ⟨y, choices, ?_, hwalk, ?_⟩
  · simpa [R] using hy
  · simpa [R] using hepow

set_option maxHeartbeats 1500000 in
/-- The rejection count of Step 3: the number of edges of `G` rejected by the assignment decoded
from the read-off assignment of `τ` is at most the number of edges of the two-step power rejected
by `τ`. -/
theorem occurrenceReadAssignment_unsatCount_le_power_unsatCount
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    G.unsatCount
        (LongCode.occDecodeVal G
          (occurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (occurrenceSupportRegularizedCompleteCompose G) hreg τ))) ≤
      (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ := by
  classical
  let R := occurrenceSupportRegularizedCompleteCompose G
  let σ : Assignment (occurrenceSupportVertex G) (Fin 8) :=
    poweredReadAssignment R hreg τ
  let σraw : Assignment (LongCode.OccGVar G) (Fin 8) :=
    occurrenceSupportExtendAssignment G σ
  let c₀ : LongCode.BCoin (LongCode.sE S) :=
    Classical.choice (inferInstance : Nonempty (LongCode.BCoin (LongCode.sE S)))
  have hcenter : ∀ r : Occ G, ∃ x : occurrenceLocalVertex G r,
      x.1.1 = LongCode.OccGVar.ZT r c₀ := by
    intro r
    have hc : LongCode.OccGVar.ZT r c₀ ∈
        supportVertices (LongCode.occGadgetGraph G r) := by
      unfold supportVertices
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨LongCode.occTEdge G r c₀ 0, ?_, ?_⟩
      · unfold LongCode.occGadgetGraph
        rw [Multiset.mem_add]
        left
        rw [Multiset.mem_add]
        left
        unfold LongCode.occTEdges
        rw [Multiset.mem_map]
        exact ⟨(c₀, 0), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
      · exact Or.inl rfl
    have hglobal : LongCode.OccGVar.ZT r c₀ ∈ occurrenceSupport G := by
      unfold occurrenceSupport
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨r, hc⟩⟩
    exact ⟨⟨⟨LongCode.OccGVar.ZT r c₀, hglobal⟩, hc⟩, rfl⟩
  let center : (r : Occ G) → occurrenceLocalVertex G r :=
    fun r => Classical.choose (hcenter r)
  have hcenter_spec (r : Occ G) :
      (center r).1.1 = LongCode.OccGVar.ZT r c₀ :=
    Classical.choose_spec (hcenter r)
  let badSource : Occ G → Prop :=
    fun r => ¬ SatisfiesEdge (LongCode.occDecodeVal G σraw)
      (LongCode.occEdge G r)
  let badPower :
      (occurrenceSupportVertex G × (Fin 2 → Fin d)) → Prop :=
    fun p =>
      ¬ SatisfiesEdge τ
        (let v := walkEnd R hreg 2 p.1 p.2
         {fst := p.1, snd := v, rel := poweredRel R hreg 2 p.1 v})
  let witness :
      ∀ r : {r : Occ G // badSource r},
        ∃ y : occurrenceLocalVertex G r.1, ∃ choices : Fin 2 → Fin d,
          (τ (center r.1).1, τ y.1) ∉ poweredRel R hreg 2
              (center r.1).1 y.1 ∧
          walkEnd R hreg 2 (center r.1).1 choices = y.1 ∧
          ({fst := (center r.1).1, snd := y.1,
              rel := poweredRel R hreg 2 (center r.1).1 y.1} :
            ConstraintEdge (occurrenceSupportVertex G)
              (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 := by
    intro r
    have hfail :
        ¬ SatisfiesEdge
          (LongCode.occDecodeVal G
            (occurrenceSupportExtendAssignment G
              (poweredReadAssignment R hreg τ)))
          (LongCode.occEdge G r.1) := by
      simpa [σraw, σ, R] using r.2
    simpa [R] using
      (exists_rejected_power_edge_of_unsatisfied_source_occurrence
        G r.1 hreg τ (center r.1) hfail)
  let yOf :
      ∀ r : {r : Occ G // badSource r}, occurrenceLocalVertex G r.1 :=
    fun r => Classical.choose (witness r)
  let choicesOf :
      ∀ r : {r : Occ G // badSource r}, Fin 2 → Fin d :=
    fun r => Classical.choose (Classical.choose_spec (witness r))
  have witness_spec (r : {r : Occ G // badSource r}) :
      (τ (center r.1).1, τ (yOf r).1) ∉ poweredRel R hreg 2
          (center r.1).1 (yOf r).1 ∧
        walkEnd R hreg 2 (center r.1).1 (choicesOf r) = (yOf r).1 ∧
        ({fst := (center r.1).1, snd := (yOf r).1,
            rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (occurrenceSupportVertex G)
            (BallAlphabet (S := Fin 8) d 2)) ∈ powerEdges R hreg 2 :=
    Classical.choose_spec (Classical.choose_spec (witness r))
  have hbadOf (r : {r : Occ G // badSource r}) :
      badPower ((center r.1).1, choicesOf r) := by
    rcases witness_spec r with ⟨hy, hwalk, _hepow⟩
    have hbadedge : ¬ SatisfiesEdge τ
        ({fst := (center r.1).1, snd := (yOf r).1,
          rel := poweredRel R hreg 2 (center r.1).1 (yOf r).1} :
          ConstraintEdge (occurrenceSupportVertex G)
            (BallAlphabet (S := Fin 8) d 2)) := by
      simpa [SatisfiesEdge] using hy
    change ¬ SatisfiesEdge τ
      (let v := walkEnd R hreg 2 (center r.1).1 (choicesOf r)
       {fst := (center r.1).1, snd := v,
        rel := poweredRel R hreg 2 (center r.1).1 v})
    rw [hwalk]
    exact hbadedge
  let f :
      {r : Occ G // badSource r} →
        {p : occurrenceSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
    fun r => ⟨((center r.1).1, choicesOf r), hbadOf r⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hcenter_eq :
        (center a.1).1 = (center b.1).1 := by
      have hp0 := congrArg
        (fun q : {p : occurrenceSupportVertex G × (Fin 2 → Fin d) // badPower p} =>
          q.1.1) hab
      dsimp [f] at hp0
      exact hp0
    have hvar :
        (center a.1).1.1 = (center b.1).1.1 :=
      congrArg Subtype.val hcenter_eq
    have hzt :
        LongCode.OccGVar.ZT a.1 c₀ = LongCode.OccGVar.ZT b.1 c₀ := by
      rw [hcenter_spec a.1, hcenter_spec b.1] at hvar
      exact hvar
    have habval : a.1 = b.1 := by
      injection hzt
    exact Subtype.ext habval
  have hsource :
      Fintype.card {r : Occ G // badSource r} =
        G.unsatCount (LongCode.occDecodeVal G σraw) := by
    dsimp [badSource]
    change Fintype.card
        {r : Occ G // ¬ SatisfiesEdge
          (LongCode.occDecodeVal G σraw) (occAt G r)} =
      G.unsatCount (LongCode.occDecodeVal G σraw)
    rw [card_occ_subtype G (fun e : ConstraintEdge V S =>
      ¬ SatisfiesEdge (LongCode.occDecodeVal G σraw) e)]
    rfl
  have hpow :
      (power R hreg 2).unsatCount τ =
        ∑ u : occurrenceSupportVertex G,
          ((Finset.univ : Finset (Fin 2 → Fin d)).filter
            (fun choices =>
              ¬ SatisfiesEdge τ
                (let v := walkEnd R hreg 2 u choices
                 {fst := u, snd := v, rel := poweredRel R hreg 2 u v}))).card := by
    unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges power powerEdges
    rw [Multiset.filter_bind, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Function.comp_apply]
    rw [← Multiset.countP_eq_card_filter, Multiset.countP_map]
    rw [← Finset.filter_val, ← Finset.card_def]
  have hpower :
      Fintype.card
          {p : occurrenceSupportVertex G × (Fin 2 → Fin d) // badPower p} =
        (power R hreg 2).unsatCount τ := by
    dsimp [badPower]
    rw [Fintype.card_subtype]
    rw [Finset.card_eq_sum_ones]
    rw [Finset.sum_filter]
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
    rw [hpow]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    G.unsatCount (LongCode.occDecodeVal G σraw) =
        Fintype.card {r : Occ G // badSource r} := hsource.symm
    _ ≤ Fintype.card
        {p : occurrenceSupportVertex G × (Fin 2 → Fin d) // badPower p} :=
      Fintype.card_le_of_injective f hf_inj
    _ = (power R hreg 2).unsatCount τ := hpower

/-! ### Explicit denominator normalization for the occurrence carrier

The exact source-to-power injection above has one source occurrence per rejected walk,
not one rejected walk per powered edge.  The next two statements retain that distinction:
they bound the shared-vertex carrier by the disjoint local occurrence carriers and then
state the resulting scaled multiplicity inequality without dividing by either edge count.
-/

theorem occurrenceSupportVertex_card_le_occurrenceCount_mul_localModel
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) :
    Fintype.card (occurrenceSupportVertex G) ≤
      G.numEdges * Fintype.card (occurrenceLocalVarModel S) := by
  classical
  have hsub :
      occurrenceSupport G ⊆
        (Finset.univ : Finset (Occ G)).biUnion
          (fun r => supportVertices (LongCode.occGadgetGraph G r)) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨r, hr⟩ := hx'
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩
  calc
    Fintype.card (occurrenceSupportVertex G) =
        (occurrenceSupport G).card := by
      simp [occurrenceSupportVertex]
    _ ≤ ((Finset.univ : Finset (Occ G)).biUnion
          (fun r => supportVertices (LongCode.occGadgetGraph G r))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ r : Occ G,
        (supportVertices (LongCode.occGadgetGraph G r)).card := by
      simpa using
        (Finset.card_biUnion_le
          (s := (Finset.univ : Finset (Occ G)))
          (t := fun r => supportVertices (LongCode.occGadgetGraph G r)))
    _ ≤ ∑ _r : Occ G, Fintype.card (occurrenceLocalVarModel S) := by
      apply Finset.sum_le_sum
      intro r hr
      exact occurrenceGadget_support_card_le_localVarModel_card G r
    _ = G.numEdges * Fintype.card (occurrenceLocalVarModel S) := by
      rw [← LongCode.card_occ G]
      simp

set_option maxHeartbeats 1500000 in
/-- The cross-multiplied form of the fraction bound: with `K = Fintype.card
(occurrenceLocalVarModel S)`, the count of `G`-edges rejected by the decoded read-off assignment
times the number of powered edges is at most `K * d ^ 2` times the count of powered edges rejected
by `τ` times `G.numEdges`. -/
theorem occurrenceReadAssignment_scaled_unsatCount_mul_numEdges_le
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2)) :
    G.unsatCount
        (LongCode.occDecodeVal G
          (occurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (occurrenceSupportRegularizedCompleteCompose G) hreg τ))) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).numEdges ≤
      (Fintype.card (occurrenceLocalVarModel S) * d ^ 2) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          G.numEdges := by
  have hcount :=
    occurrenceReadAssignment_unsatCount_le_power_unsatCount G hreg τ
  have hcard :
      Fintype.card (occurrenceSupportVertex G) ≤
        G.numEdges * Fintype.card (occurrenceLocalVarModel S) :=
    occurrenceSupportVertex_card_le_occurrenceCount_mul_localModel G
  have hnum :
      (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).numEdges ≤
        (Fintype.card (occurrenceLocalVarModel S) * d ^ 2) * G.numEdges := by
    rw [numEdges_power]
    calc
      Fintype.card (occurrenceSupportVertex G) * d ^ 2 ≤
          (G.numEdges * Fintype.card (occurrenceLocalVarModel S)) * d ^ 2 :=
        Nat.mul_le_mul_right _ hcard
      _ = (Fintype.card (occurrenceLocalVarModel S) * d ^ 2) * G.numEdges := by
        ring
  calc
    G.unsatCount
        (LongCode.occDecodeVal G
          (occurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (occurrenceSupportRegularizedCompleteCompose G) hreg τ))) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).numEdges ≤
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).numEdges :=
      Nat.mul_le_mul_right _ hcount
    _ ≤ (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ *
        ((Fintype.card (occurrenceLocalVarModel S) * d ^ 2) * G.numEdges) :=
      Nat.mul_le_mul_left _ hnum
    _ = (Fintype.card (occurrenceLocalVarModel S) * d ^ 2) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatCount τ *
          G.numEdges := by
      ring

theorem occurrenceSupportVertex_nonempty_of_numEdges_pos
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) (hE : 0 < G.numEdges) :
    Nonempty (occurrenceSupportVertex G) := by
  classical
  have hcardOcc : 0 < Fintype.card (Occ G) := by
    rw [LongCode.card_occ G]
    exact hE
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hcardOcc
  let c₀ : LongCode.BCoin (LongCode.sE S) :=
    Classical.choice (inferInstance : Nonempty (LongCode.BCoin (LongCode.sE S)))
  have hc : LongCode.OccGVar.ZT r c₀ ∈
      supportVertices (LongCode.occGadgetGraph G r) := by
    unfold supportVertices
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨LongCode.occTEdge G r c₀ 0, ?_, ?_⟩
    · unfold LongCode.occGadgetGraph
      rw [Multiset.mem_add]
      left
      rw [Multiset.mem_add]
      left
      unfold LongCode.occTEdges
      rw [Multiset.mem_map]
      exact ⟨(c₀, 0), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    · exact Or.inl rfl
  have hglobal : LongCode.OccGVar.ZT r c₀ ∈ occurrenceSupport G := by
    unfold occurrenceSupport
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨r, hc⟩⟩
  exact ⟨⟨LongCode.OccGVar.ZT r c₀, hglobal⟩⟩

theorem occurrenceSupportRegularizedCompleteCompose_degree_pos
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    0 < d := by
  classical
  obtain ⟨u⟩ :=
    occurrenceSupportVertex_nonempty_of_numEdges_pos G hE
  obtain ⟨e, he, hfst, _hsnd⟩ :=
    occurrenceSupportRegularizedCompleteCompose_hasSelfLoops G u
  have hfstmem :
      e ∈ (occurrenceSupportRegularizedCompleteCompose G).edges.filter
        (fun e => e.fst = u) :=
    Multiset.mem_filter.mpr ⟨he, hfst⟩
  have hcard :
      0 <
        ((occurrenceSupportRegularizedCompleteCompose G).edges.filter
          (fun e => e.fst = u)).card := by
    apply Multiset.card_pos.mpr
    intro hz
    rw [hz] at hfstmem
    simp at hfstmem
  have hdeg : 0 <
      (occurrenceSupportRegularizedCompleteCompose G).degreeOn u := by
    unfold ConstraintGraph.degreeOn
    omega
  rw [← hreg u]
  exact hdeg

theorem occurrenceSupportRegularizedCompleteCompose_degree_le_of_source_regular
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    d ≤ 2 *
      (2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) + 1) := by
  obtain ⟨u⟩ := occurrenceSupportVertex_nonempty_of_numEdges_pos G hE
  have hcanonical := occurrenceSupportRegularizedCompleteCompose_isRegular G u
  have hd_eq :
      d = 2 * (mryMaxDegree (occurrenceSupportRestrictedCompleteCompose G) + 1) := by
    calc
      d = (occurrenceSupportRegularizedCompleteCompose G).degreeOn u :=
        (hreg u).symm
      _ = 2 * (mryMaxDegree (occurrenceSupportRestrictedCompleteCompose G) + 1) :=
        hcanonical
  rw [hd_eq]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right
    (occurrenceSupportRestrictedCompleteCompose_mryMaxDegree_le G hG) 1

set_option maxHeartbeats 1500000 in
/-- Rejection fractions: the fraction of edges of `G` rejected by the decoded read-off assignment is
at most `Fintype.card (occurrenceLocalVarModel S) * d ^ 2` times the fraction of powered edges
rejected by `τ`. -/
theorem occurrenceReadAssignment_unsatFracOn_le_constant_mul_power_unsatFracOn
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (hE : 0 < G.numEdges) :
    G.unsatFracOn
        (LongCode.occDecodeVal G
          (occurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (occurrenceSupportRegularizedCompleteCompose G) hreg τ))) ≤
      (Fintype.card (occurrenceLocalVarModel S) * d ^ 2 : ℝ) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
  let R := occurrenceSupportRegularizedCompleteCompose G
  let σraw : Assignment (LongCode.OccGVar G) (Fin 8) :=
    occurrenceSupportExtendAssignment G
      (poweredReadAssignment R hreg τ)
  let σsource : Assignment V S := LongCode.occDecodeVal G σraw
  have hscaled :=
    occurrenceReadAssignment_scaled_unsatCount_mul_numEdges_le G hreg τ
  have hscaledN :
      G.unsatCount σsource * (power R hreg 2).numEdges ≤
        (Fintype.card (occurrenceLocalVarModel S) * d ^ 2) *
          (power R hreg 2).unsatCount τ * G.numEdges := by
    simpa [σsource, σraw, R] using hscaled
  have hRpos : Nonempty (occurrenceSupportVertex G) :=
    occurrenceSupportVertex_nonempty_of_numEdges_pos G hE
  have hdpos : 0 < d :=
    occurrenceSupportRegularizedCompleteCompose_degree_pos G hreg hE
  have hcardRpos : 0 < Fintype.card (occurrenceSupportVertex G) :=
    Fintype.card_pos_iff.mpr hRpos
  have hNpos : 0 < (power R hreg 2).numEdges := by
    rw [numEdges_power]
    exact Nat.mul_pos hcardRpos (Nat.pow_pos hdpos)
  have hER : (0 : ℝ) < (G.numEdges : ℝ) := by
    exact_mod_cast hE
  have hNR : (0 : ℝ) < ((power R hreg 2).numEdges : ℝ) := by
    exact_mod_cast hNpos
  have hscaledR0 :
      ((G.unsatCount σsource * (power R hreg 2).numEdges : ℕ) : ℝ) ≤
        (((Fintype.card (occurrenceLocalVarModel S) * d ^ 2) *
          (power R hreg 2).unsatCount τ * G.numEdges : ℕ) : ℝ) := by
    exact_mod_cast hscaledN
  have hscaledR :
      (G.unsatCount σsource : ℝ) *
          ((power R hreg 2).numEdges : ℝ) ≤
        (Fintype.card (occurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using hscaledR0
  unfold ConstraintGraph.unsatFracOn
  apply (div_le_iff₀ hER).2
  have hdiv :
      (G.unsatCount σsource : ℝ) ≤
        ((Fintype.card (occurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ)) /
          ((power R hreg 2).numEdges : ℝ) := by
    apply (le_div_iff₀ hNR).2
    exact hscaledR
  calc
    (G.unsatCount σsource : ℝ) ≤
        ((Fintype.card (occurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) *
            (G.numEdges : ℝ)) /
          ((power R hreg 2).numEdges : ℝ) := hdiv
    _ = ((Fintype.card (occurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          ((power R hreg 2).unsatCount τ : ℝ) /
            ((power R hreg 2).numEdges : ℝ)) *
          (G.numEdges : ℝ) := by
      field_simp
    _ = ((Fintype.card (occurrenceLocalVarModel S) * d ^ 2 : ℝ) *
          (((power R hreg 2).unsatCount τ : ℝ) /
            ((power R hreg 2).numEdges : ℝ))) *
          (G.numEdges : ℝ) := by
      ring

set_option maxHeartbeats 1500000 in
/-- The bound of `occurrenceReadAssignment_unsatFracOn_le_constant_mul_power_unsatFracOn` with the
powered degree `d` replaced by a bound depending only on `S` and the degree `D` of the
`D`-regular source graph. -/
theorem occurrenceReadAssignment_unsatFracOn_le_bounded_source_constant_mul_power_unsatFracOn
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (hE : 0 < G.numEdges) :
    G.unsatFracOn
        (LongCode.occDecodeVal G
          (occurrenceSupportExtendAssignment G
            (poweredReadAssignment
              (occurrenceSupportRegularizedCompleteCompose G) hreg τ))) ≤
      (Fintype.card (occurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
  let K : ℕ := Fintype.card (occurrenceLocalVarModel S)
  let B : ℕ := 2 * (2 * K ^ 2 * (D + 1) + 1)
  have hdB : d ≤ B := by
    dsimp [B, K]
    exact occurrenceSupportRegularizedCompleteCompose_degree_le_of_source_regular
      G hG hreg hE
  have hfactorN : K * d ^ 2 ≤ K * B ^ 2 := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdB 2)
  have hfactor : (K * d ^ 2 : ℝ) ≤ (K * B ^ 2 : ℝ) := by
    exact_mod_cast hfactorN
  have hfrac :=
    occurrenceReadAssignment_unsatFracOn_le_constant_mul_power_unsatFracOn G hreg τ hE
  have hpow0 : 0 ≤
      (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
    ConstraintGraph.unsatFracOn_nonneg
      (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2) τ
  have hmono :
      (K * d ^ 2 : ℝ) *
          (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ ≤
        (K * B ^ 2 : ℝ) *
          (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
    mul_le_mul_of_nonneg_right hfactor hpow0
  calc
    _ ≤ (K * d ^ 2 : ℝ) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
      simpa [K] using hfrac
    _ ≤ (K * B ^ 2 : ℝ) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := hmono
    _ = (Fintype.card (occurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ := by
      dsimp [B, K]
      norm_num [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

/-- Soundness of the contrived powering: for a `D`-regular source graph `G` with at least one edge,
`G.UNSAT` is at most a constant depending only on `S` and `D` times the `UNSAT` value of the
two-step power of `occurrenceSupportRegularizedCompleteCompose G`. -/
theorem occurrenceSupportRegularizedCompleteCompose_source_UNSAT_le_constant_mul_power_UNSAT
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (G : ConstraintGraph V S) {D d : ℕ}
    (hG : G.IsRegular D)
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (hE : 0 < G.numEdges) :
    G.UNSAT ≤
      (Fintype.card (occurrenceLocalVarModel S) *
        (2 * (2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
        (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).UNSAT := by
  obtain ⟨τ, hτ⟩ :=
    (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).exists_unsatFracOn_eq_UNSAT
  calc
    G.UNSAT ≤
        G.unsatFracOn
          (LongCode.occDecodeVal G
            (occurrenceSupportExtendAssignment G
              (poweredReadAssignment
                (occurrenceSupportRegularizedCompleteCompose G) hreg τ))) :=
      G.UNSAT_le _
    _ ≤
        (Fintype.card (occurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
          (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).unsatFracOn τ :=
      occurrenceReadAssignment_unsatFracOn_le_bounded_source_constant_mul_power_unsatFracOn
        G hG hreg τ hE
    _ =
        (Fintype.card (occurrenceLocalVarModel S) *
          (2 * (2 * Fintype.card (occurrenceLocalVarModel S) ^ 2 * (D + 1) + 1)) ^ 2 : ℝ) *
          (power (occurrenceSupportRegularizedCompleteCompose G) hreg 2).UNSAT := by
      rw [hτ]

/-- Each invalid center rejects all `d ^ 2` powered edges out of it, so the two-step power
rejects at least `bad.card * d ^ 2` edges when every vertex of `bad` is an invalid center. -/
theorem poweredAssignment_unsatCount_ge_invalidCenters
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (τ : Assignment V (BallAlphabet (S := S) d 2))
    (bad : Finset V)
    (hbad : ∀ u ∈ bad, ¬ poweredCenterValid G hreg τ u) :
    bad.card * d ^ 2 ≤ (power G hreg 2).unsatCount τ := by
  classical
  have hpow :
      (power G hreg 2).unsatCount τ =
        ∑ u : V,
          ((Finset.univ : Finset (Fin 2 → Fin d)).filter
            (fun choices =>
              ¬ SatisfiesEdge τ
                (let v := walkEnd G hreg 2 u choices
                 { fst := u, snd := v, rel := poweredRel G hreg 2 u v }))).card := by
    unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges power powerEdges
    rw [Multiset.filter_bind, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Function.comp_apply]
    rw [← Multiset.countP_eq_card_filter, Multiset.countP_map]
    rw [← Finset.filter_val, ← Finset.card_def]
  rw [hpow]
  calc
    bad.card * d ^ 2 =
        ∑ u ∈ bad, (Finset.univ : Finset (Fin 2 → Fin d)).card := by
          simp
    _ ≤ ∑ u : V,
        ((Finset.univ : Finset (Fin 2 → Fin d)).filter
          (fun choices =>
            ¬ SatisfiesEdge τ
              (let v := walkEnd G hreg 2 u choices
               { fst := u, snd := v, rel := poweredRel G hreg 2 u v }))).card := by
      calc
        ∑ u ∈ bad, (Finset.univ : Finset (Fin 2 → Fin d)).card ≤
            ∑ u ∈ bad,
              ((Finset.univ : Finset (Fin 2 → Fin d)).filter
                (fun choices =>
                  ¬ SatisfiesEdge τ
                    (let v := walkEnd G hreg 2 u choices
                     { fst := u, snd := v, rel := poweredRel G hreg 2 u v }))).card := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hfilter :
              (Finset.univ : Finset (Fin 2 → Fin d)).filter
                  (fun choices =>
                    ¬ SatisfiesEdge τ
                      (let v := walkEnd G hreg 2 u choices
                       { fst := u, snd := v, rel := poweredRel G hreg 2 u v })) =
                Finset.univ := by
            rw [Finset.filter_eq_self]
            intro choices hchoices
            let v := walkEnd G hreg 2 u choices
            have hrel :=
              poweredAssignment_rejects_of_not_centerValid G hreg τ u v
                (hbad u hu)
            have hsat : ¬ SatisfiesEdge τ
                ({ fst := u, snd := v, rel := poweredRel G hreg 2 u v } :
                  ConstraintEdge V (BallAlphabet (S := S) d 2)) := by
              simpa [SatisfiesEdge] using hrel
            simpa [v] using hsat
          rw [hfilter]
        _ ≤ ∑ u : V,
            ((Finset.univ : Finset (Fin 2 → Fin d)).filter
              (fun choices =>
                ¬ SatisfiesEdge τ
                  (let v := walkEnd G hreg 2 u choices
                   { fst := u, snd := v, rel := poweredRel G hreg 2 u v }))).card := by
          simpa using
            (Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun u : V =>
                ((Finset.univ : Finset (Fin 2 → Fin d)).filter
                  (fun choices =>
                    ¬ SatisfiesEdge τ
                      (let v := walkEnd G hreg 2 u choices
                       { fst := u, snd := v, rel := poweredRel G hreg 2 u v }))).card)
              (Finset.subset_univ bad)
              (fun u _ _ => Nat.zero_le _))

end
end Games.MRY
