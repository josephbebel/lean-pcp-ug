import PCP.Dinur.Powering.Multiset
import PCP.Dinur.Powering.Soundness

/-!
# Soundness reduction for powering of constraint graphs with multiset edges

This file transfers the finite soundness reduction of `PCP.Dinur.Powering.Soundness` from
`PoweringData` to the occurrence-walk model of `PCP.Dinur.Powering.Multiset`, in which parallel
edges of a constraint graph are distinct edge occurrences.

It proves the combinatorial part of the soundness of graph powering (Lemma 1.6 of I. Dinur,
*The PCP theorem by gap amplification*) for the powered graph `MultisetPowering.power`:

* the uniform sample space `walkSpace` is the regular-walk choice space indexing the edges of
  `MultisetPowering.power`;
* the rejection probability on that space equals `(power G hreg t).unsatFracOn sigmaTilde`
  (`walkRejectProb_eq_unsatFracOn`);
* every walk with a positive hit count `Ncount` rejects its powered edge
  (`walkRejects_of_Ncount_pos`); and
* consequently the Paley–Zygmund inequality of `PCP.Dinur.Powering.Soundness` turns first- and
  second-moment bounds on `Ncount` into an `UNSAT` lower bound for the powered graph
  (`UNSAT_power_ge_amplified_of_moments`).

The moment estimates themselves, the spectral part of Dinur's proof, are proved in
`PCP.Dinur.Powering.FirstMoment` and `PCP.Dinur.Powering.SecondMoment`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The occurrence-walk sample space and rejection probability -/

/-- A length-`t` occurrence walk is a start vertex and its `t` regular-walk
choices. -/
abbrev WalkIndex (V : Type*) (d t : ℕ) : Type _ :=
  (_ : V) × (Fin t → Fin d)

/-- The finite sample space used by `MultisetPowering.power`. -/
noncomputable def walkSpace (G : ConstraintGraph V S) {d : ℕ}
    (_hreg : G.IsRegular d) (t : ℕ) : Finset (WalkIndex V d t) :=
  (Finset.univ : Finset V).sigma fun _ => Finset.univ

/-- Endpoint of a sampled occurrence walk. -/
noncomputable def walkEndpoint (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (x : WalkIndex V d t) : V :=
  walkEnd G hreg t x.1 x.2

/-- Vertex reached after a prefix of length `j` of a sampled occurrence walk. -/
noncomputable def walkVertex (G : ConstraintGraph V S) {d t : ℕ}
    (hreg : G.IsRegular d) (x : WalkIndex V d t) (j : ℕ) (hj : j ≤ t) : V :=
  walkEnd G hreg j x.1 (fun r : Fin j => x.2 ⟨r.1, lt_of_lt_of_le r.2 hj⟩)

/-- The dart traversed at step `i`, where steps are numbered `1, ..., t`. -/
noncomputable def walkStepDart (G : ConstraintGraph V S) {d t : ℕ}
    (hreg : G.IsRegular d) (x : WalkIndex V d t) (i : ℕ)
    (hpos : 0 < i) (hle : i ≤ t) : Dart G :=
  dartAt G hreg (walkVertex G hreg x (i - 1) (by omega))
    (x.2 ⟨i - 1, by omega⟩)

/-- A sampled walk rejects the powered edge selected by its endpoints. -/
def walkRejects (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) : Prop :=
  (sigmaTilde x.1, sigmaTilde (walkEndpoint G hreg t x)) ∉
    poweredRel G hreg t x.1 (walkEndpoint G hreg t x)

noncomputable instance walkRejectsDecidable (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) :
    Decidable (walkRejects G hreg t sigmaTilde x) := by
  unfold walkRejects
  infer_instance

omit [Fintype S] [DecidableEq S] in
/-- The occurrence-walk sample space has the same cardinality as the powered
edge multiset. -/
theorem walkSpace_card (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) :
    (walkSpace G hreg t).card = Fintype.card V * d ^ t := by
  classical
  simp [walkSpace]

/-- The walk-space cardinality is exactly the number of powered edges. -/
theorem walkSpace_card_eq_numEdges (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) :
    (walkSpace G hreg t).card = (power G hreg t).numEdges := by
  rw [walkSpace_card, numEdges_power]

/-- Rejected powered edges are counted by rejected occurrence-walk choices. -/
theorem unsatCount_power_eq_walkRejects_card (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) :
    (power G hreg t).unsatCount sigmaTilde =
      ((walkSpace G hreg t).filter (walkRejects G hreg t sigmaTilde)).card := by
  classical
  unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges
  unfold power powerEdges walkSpace
  rw [Multiset.filter_bind, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
  rw [Finset.filter_sigma, Finset.card_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold walkRejects walkEndpoint
  simp only [Function.comp_apply]
  rw [← Multiset.countP_eq_card_filter, Multiset.countP_map,
    ← Finset.filter_val, ← Finset.card_def]
  simp [ConstraintGraph.SatisfiesEdge]
  congr 1

/-- The walk-rejection probability under the uniform occurrence-walk measure. -/
noncomputable def walkRejectProb (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) : ℝ :=
  ((((walkSpace G hreg t).filter (walkRejects G hreg t sigmaTilde)).card : ℝ)) /
    ((walkSpace G hreg t).card : ℝ)

/-- Uniform occurrence-walk rejection probability equals the powered graph's
assignment-level unsat fraction. -/
theorem walkRejectProb_eq_unsatFracOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) :
    walkRejectProb G hreg t sigmaTilde =
      (power G hreg t).unsatFracOn sigmaTilde := by
  rw [walkRejectProb, ConstraintGraph.unsatFracOn,
    unsatCount_power_eq_walkRejects_card, walkSpace_card_eq_numEdges]

/-! ## Popular opinions and rejecting base occurrences -/

/-- The value that `w`'s powered opinion assigns to vertex `v`, when `v` is
seated in `w`'s ball; otherwise an arbitrary default. -/
noncomputable def opinionAt [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (w v : V) : S :=
  if h : ∃ j : Fin (ballCap d t), seat G hreg t w j = v then
    sigmaTilde w h.choose
  else
    Classical.arbitrary S

/-- Number of choice sequences of length `ballRadius t = ⌈t/2⌉` from `v` whose endpoint's opinion
assigns the value `a` to `v`. -/
noncomputable def popularCount [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (v : V) (a : S) : ℕ :=
  ((Finset.univ : Finset (Fin (ballRadius t) → Fin d)).filter
    (fun choices =>
      opinionAt G hreg t sigmaTilde (walkEnd G hreg (ballRadius t) v choices) v = a)).card

/-- The plurality assignment induced by a powered assignment. -/
noncomputable def popularOpinion [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) : Assignment V S :=
  fun v =>
    ((Finset.univ : Finset S).exists_max_image
      (popularCount G hreg t sigmaTilde v) Finset.univ_nonempty).choose

/-- The base occurrences rejected by the plurality assignment. -/
noncomputable def rejectingEdges [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) :
    Multiset (ConstraintEdge V S) :=
  G.unsatEdges (popularOpinion G hreg t sigmaTilde)

/-- The rejected-base-occurrence fraction of the plurality assignment. -/
noncomputable def rejectingEdgeFrac [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) : ℝ :=
  (Multiset.card (rejectingEdges G hreg t sigmaTilde) : ℝ) / (G.numEdges : ℝ)

omit [Fintype V] in
/-- The rejected-base-occurrence fraction is the corresponding unsat fraction. -/
theorem rejectingEdgeFrac_eq_unsatFracOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) :
    rejectingEdgeFrac G hreg t sigmaTilde =
      G.unsatFracOn (popularOpinion G hreg t sigmaTilde) := by
  rw [rejectingEdgeFrac, rejectingEdges, ConstraintGraph.unsatFracOn,
    ConstraintGraph.unsatCount]

/-- The plurality assignment cannot beat the graph's minimum unsat fraction. -/
theorem UNSAT_le_rejectingEdgeFrac [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) :
    G.UNSAT ≤ rejectingEdgeFrac G hreg t sigmaTilde := by
  rw [rejectingEdgeFrac_eq_unsatFracOn]
  exact G.UNSAT_le _

/-! ## Hit counts, and hit walks are rejected -/

/-- Walk `x` hits at step `i` (`1 ≤ i ≤ t`): the edge occurrence traversed at step `i` is rejected
by the plurality assignment, both of its endpoints lie in the balls around the walk's start and
end vertex (matched according to the orientation of the stored labelled edge), and the opinions
of the start and end vertex on those endpoints agree with the plurality assignment. -/
def hitByEdge [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) (i : ℕ) : Prop :=
  ∃ hpos : 0 < i, ∃ hle : i ≤ t,
    let a := walkStepDart G hreg x i hpos hle
    let e := dartEdge G a
    let endv := walkEndpoint G hreg t x
    let σ := popularOpinion G hreg t sigmaTilde
    ¬ SatisfiesEdge σ e ∧
      if a.2 then
        opinionAt G hreg t sigmaTilde x.1 e.fst = σ e.fst ∧
        opinionAt G hreg t sigmaTilde endv e.snd = σ e.snd ∧
        e.fst ∈ ballFinset G hreg t x.1 ∧
        e.snd ∈ ballFinset G hreg t endv
      else
        opinionAt G hreg t sigmaTilde endv e.fst = σ e.fst ∧
        opinionAt G hreg t sigmaTilde x.1 e.snd = σ e.snd ∧
        e.fst ∈ ballFinset G hreg t endv ∧
        e.snd ∈ ballFinset G hreg t x.1

noncomputable instance hitByEdgeDecidable [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) (i : ℕ) :
    Decidable (hitByEdge G hreg t sigmaTilde x i) := by
  unfold hitByEdge
  infer_instance

/-- The `{0,1}` hit indicator at a middle-window index. -/
noncomputable def Ni [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) (i : ℕ) : ℕ :=
  if hitByEdge G hreg t sigmaTilde x i then 1 else 0

/-- The number of middle-window hits of an occurrence walk. -/
noncomputable def Ncount [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) : ℕ :=
  ∑ i ∈ PoweringData.middleWindow t, Ni G hreg t sigmaTilde x i

omit [Fintype V] in
/-- Positive hit count is equivalent to some middle-window hit. -/
theorem Ncount_pos_iff [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) :
    0 < Ncount G hreg t sigmaTilde x ↔
      ∃ i ∈ PoweringData.middleWindow t, hitByEdge G hreg t sigmaTilde x i := by
  rw [Ncount, Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i, hi, hne⟩
    refine ⟨i, hi, ?_⟩
    by_contra h
    exact hne (by rw [Ni, ite_eq_right h])
  · rintro ⟨i, hi, hhit⟩
    exact ⟨i, hi, by rw [Ni, ite_eq_left hhit]; exact one_ne_zero⟩

omit [Fintype V] in
/-- If a witness assignment for a powered relation agrees with the powered
opinion on a seated ball, then a plurality-reading condition pins its value at
that ball vertex. -/
theorem witness_value_eq_popular_of_ball_mem [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (τ : Assignment V S) (center z : V)
    (hagree : ∀ j, sigmaTilde center j = τ (seat G hreg t center j))
    (hz : z ∈ ballFinset G hreg t center)
    (hop : opinionAt G hreg t sigmaTilde center z =
      popularOpinion G hreg t sigmaTilde z) :
    τ z = popularOpinion G hreg t sigmaTilde z := by
  let hex : ∃ j : Fin (ballCap d t), seat G hreg t center j = z :=
    seat_surjOn_ball G hreg t center hz
  let j : Fin (ballCap d t) := hex.choose
  have hj : seat G hreg t center j = z := hex.choose_spec
  have hread : opinionAt G hreg t sigmaTilde center z = sigmaTilde center j := by
    unfold opinionAt
    rw [dite_eq_left hex]
  have hτ : sigmaTilde center j = τ z := by
    rw [hagree j, hj]
  rw [← hop, hread, hτ]

/-- A walk with a hit rejects its powered edge. -/
theorem walkRejects_of_hitByEdge [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) {i : ℕ}
    (hhit : hitByEdge G hreg t sigmaTilde x i) :
    walkRejects G hreg t sigmaTilde x := by
  classical
  rcases hhit with ⟨hpos, hle, hhit⟩
  set a := walkStepDart G hreg x i hpos hle with ha
  set e := dartEdge G a with he
  set endv := walkEndpoint G hreg t x with hendv
  set σ := popularOpinion G hreg t sigmaTilde with hσ
  unfold walkRejects
  rw [mem_poweredRel]
  rintro ⟨τ, hstart, hend, hlocal⟩
  have hrej : ¬ SatisfiesEdge σ e := hhit.1
  have hsatisfies : SatisfiesEdge τ e := by
    by_cases hb : a.2
    · simp [hb] at hhit
      exact hlocal a.1
        (Finset.mem_union_left _ hhit.2.2.2.1)
        (Finset.mem_union_right _ hhit.2.2.2.2)
    · simp [hb] at hhit
      exact hlocal a.1
        (Finset.mem_union_right _ hhit.2.2.2.1)
        (Finset.mem_union_left _ hhit.2.2.2.2)
  have hfst : τ e.fst = σ e.fst := by
    by_cases hb : a.2
    · simp [hb] at hhit
      exact witness_value_eq_popular_of_ball_mem G hreg t sigmaTilde τ x.1 e.fst
        hstart hhit.2.2.2.1 hhit.2.1
    · simp [hb] at hhit
      exact witness_value_eq_popular_of_ball_mem G hreg t sigmaTilde τ endv e.fst
        hend hhit.2.2.2.1 hhit.2.1
  have hsnd : τ e.snd = σ e.snd := by
    by_cases hb : a.2
    · simp [hb] at hhit
      exact witness_value_eq_popular_of_ball_mem G hreg t sigmaTilde τ endv e.snd
        hend hhit.2.2.2.2 hhit.2.2.1
    · simp [hb] at hhit
      exact witness_value_eq_popular_of_ball_mem G hreg t sigmaTilde τ x.1 e.snd
        hstart hhit.2.2.2.2 hhit.2.2.1
  apply hrej
  unfold SatisfiesEdge at hsatisfies ⊢
  rw [← hfst, ← hsnd]
  exact hsatisfies

/-- A positive hit count forces powered-edge rejection. -/
theorem walkRejects_of_Ncount_pos [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t)
    (hN : 0 < Ncount G hreg t sigmaTilde x) :
    walkRejects G hreg t sigmaTilde x := by
  obtain ⟨i, _hi, hhit⟩ := (Ncount_pos_iff G hreg t sigmaTilde x).mp hN
  exact walkRejects_of_hitByEdge G hreg t sigmaTilde x hhit

/-- `Pr[N > 0]` is bounded by the powered graph's unsat fraction for the given
powered assignment. -/
theorem prob_Ncount_pos_le_unsatFracOn [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (hcard : 0 < (walkSpace G hreg t).card) :
    ((((walkSpace G hreg t).filter
        (fun x => 0 < Ncount G hreg t sigmaTilde x)).card : ℝ)) /
        ((walkSpace G hreg t).card : ℝ) ≤
      (power G hreg t).unsatFracOn sigmaTilde := by
  rw [← walkRejectProb_eq_unsatFracOn G hreg t sigmaTilde, walkRejectProb]
  have hsub : (walkSpace G hreg t).filter
      (fun x => 0 < Ncount G hreg t sigmaTilde x) ⊆
      (walkSpace G hreg t).filter (walkRejects G hreg t sigmaTilde) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, walkRejects_of_Ncount_pos G hreg t sigmaTilde x hx.2⟩
  have hcardle :
      ((((walkSpace G hreg t).filter
          (fun x => 0 < Ncount G hreg t sigmaTilde x)).card : ℝ)) ≤
        ((((walkSpace G hreg t).filter
          (walkRejects G hreg t sigmaTilde)).card : ℝ)) := by
    exact_mod_cast Finset.card_le_card hsub
  gcongr

/-- `Pr[N > 0]` is bounded by the powered graph's `UNSAT` for a minimising
powered assignment. -/
theorem prob_Ncount_pos_le_UNSAT_power [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (hmin : (power G hreg t).unsatFracOn sigmaTilde = (power G hreg t).UNSAT)
    (hcard : 0 < (walkSpace G hreg t).card) :
    ((((walkSpace G hreg t).filter
        (fun x => 0 < Ncount G hreg t sigmaTilde x)).card : ℝ)) /
        ((walkSpace G hreg t).card : ℝ) ≤
      (power G hreg t).UNSAT := by
  rw [← hmin]
  exact prob_Ncount_pos_le_unsatFracOn G hreg t sigmaTilde hcard

/-! ## From moment bounds to a lower bound on the powered `UNSAT` -/

/-- Paley–Zygmund amplification on the occurrence-walk space. For a minimizing powered assignment
`sigmaTilde`, constants `c₁, c₂ > 0`, `u ≥ 0`, and `rho ≥ min(u, 1/t)`, if `E[Ncount] ≥ c₁·√t·rho`,
`E[Ncount²] > 0` and `E[Ncount²] ≤ c₂·√t·rho` under the uniform measure on `walkSpace`, then
`(c₁²/c₂)·√t·min(u, 1/t) ≤ (power G hreg t).UNSAT`. -/
theorem walk_amplification_to_unsat [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (hmin : (power G hreg t).unsatFracOn sigmaTilde = (power G hreg t).UNSAT)
    (hcard : 0 < (walkSpace G hreg t).card)
    (c1 c2 u rho : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hu : 0 ≤ u)
    (hmin_le_rho : min u (1 / t) ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤
      ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((Ncount G hreg t sigmaTilde x : ℝ)))
    (hEN2pos : 0 < ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((Ncount G hreg t sigmaTilde x : ℝ)) ^ 2)
    (hEN2 : (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((Ncount G hreg t sigmaTilde x : ℝ)) ^ 2) ≤
      c2 * Real.sqrt t * rho) :
    (c1 ^ 2 / c2) * Real.sqrt t * min u (1 / t) ≤ (power G hreg t).UNSAT := by
  classical
  set s := walkSpace G hreg t with hs
  set w : WalkIndex V d t → ℝ := fun _ => 1 / (s.card : ℝ) with hwdef
  set N : WalkIndex V d t → ℝ := fun x => (Ncount G hreg t sigmaTilde x : ℝ) with hNdef
  have hw : ∀ x ∈ s, 0 ≤ w x := by
    intro x _; rw [hwdef]; positivity
  have hN : ∀ x ∈ s, 0 ≤ N x := by
    intro x _; rw [hNdef]; positivity
  have hpred : ∀ x, (0 < N x) ↔ (0 < Ncount G hreg t sigmaTilde x) := by
    intro x
    simp only [hNdef, Nat.cast_pos]
  have hfiltereq :
      s.filter (fun x => 0 < N x) =
        s.filter (fun x => 0 < Ncount G hreg t sigmaTilde x) := by
    apply Finset.filter_congr
    intro x _
    simp only [hpred x]
  have hrej : (∑ x ∈ s.filter (fun x => 0 < N x), w x) ≤ (power G hreg t).UNSAT := by
    have hsum :
        (∑ x ∈ s.filter (fun x => 0 < N x), w x) =
          ((((s.filter (fun x => 0 < Ncount G hreg t sigmaTilde x)).card : ℝ))) /
            (s.card : ℝ) := by
      rw [hwdef, hfiltereq]
      exact PoweringData.uniform_filter_sum s
        (fun x => 0 < Ncount G hreg t sigmaTilde x)
    rw [hsum, hs]
    exact prob_Ncount_pos_le_UNSAT_power G hreg t sigmaTilde hmin hcard
  have htR : (0 : ℝ) ≤ (t : ℝ) := by positivity
  exact PoweringData.amplification_to_unsat s w N hw hN c1 c2 (t : ℝ) u rho
    (power G hreg t).UNSAT hc1 hc2 htR hu hmin_le_rho hEN hEN2pos hEN2 hrej

/-- The case `u = G.UNSAT` of `walk_amplification_to_unsat`: the moment bounds on `Ncount` give
`(c₁²/c₂)·√t·min(G.UNSAT, 1/t) ≤ (power G hreg t).UNSAT`. -/
theorem UNSAT_power_ge_amplified_of_moments [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (hmin : (power G hreg t).unsatFracOn sigmaTilde = (power G hreg t).UNSAT)
    (hcard : 0 < (walkSpace G hreg t).card)
    (c1 c2 rho : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hmin_le_rho : min G.UNSAT (1 / t) ≤ rho)
    (hEN : c1 * Real.sqrt t * rho ≤
      ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((Ncount G hreg t sigmaTilde x : ℝ)))
    (hEN2pos : 0 < ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((Ncount G hreg t sigmaTilde x : ℝ)) ^ 2)
    (hEN2 : (∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((Ncount G hreg t sigmaTilde x : ℝ)) ^ 2) ≤
      c2 * Real.sqrt t * rho) :
    (c1 ^ 2 / c2) * Real.sqrt t * min G.UNSAT (1 / t) ≤ (power G hreg t).UNSAT :=
  walk_amplification_to_unsat G hreg t sigmaTilde hmin hcard c1 c2 G.UNSAT rho
    hc1 hc2 (G.UNSAT_nonneg) hmin_le_rho hEN hEN2pos hEN2

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
