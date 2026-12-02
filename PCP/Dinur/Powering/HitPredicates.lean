import PCP.Dinur.Powering.MultisetSoundness

/-!
# Hit predicates for an arbitrary decoded assignment

In Dinur's amplification argument (I. Dinur, *The PCP theorem by gap amplification*, §6), an
assignment `sigmaTilde` to the powered graph is decoded to an assignment of the original graph,
and a walk is *hit* at step `i` if that step traverses an edge rejected by the decoded
assignment while both walk ends hold the decoded values at its endpoints.
`PCP.Dinur.Powering.MultisetSoundness` defines the hit predicate `hitByEdge` and the counts `Ni`,
`Ncount` for the multiset (occurrence) power with the decoded assignment fixed to the plurality
assignment `popularOpinion G hreg t sigmaTilde`. This file defines the variants `hitByEdgeOn`,
`NiOn`, `NcountOn` in which the decoded assignment is an explicit parameter `σ`, and shows
(`hitByEdge_eq_on`, `Ni_eq_on`, `Ncount_eq_on`) that the original objects are the case
`σ = popularOpinion …`.

The rejection lemmas hold for every `σ`, with the same proofs:

* `witness_value_eq_decoder_of_ball_memOn` (generalizing `witness_value_eq_popular_of_ball_mem`);
* `walkRejects_of_hitByEdgeOn` and `walkRejects_of_NcountOn_pos` (generalizing
  `walkRejects_of_hitByEdge` and `walkRejects_of_Ncount_pos`), whose conclusion
  `walkRejects G hreg t sigmaTilde x` does not mention `σ`;
* `prob_NcountOn_pos_le_unsatFracOn` (generalizing `prob_Ncount_pos_le_unsatFracOn`): the
  probability that a walk has a hit is at most the fraction of powered edges rejected by
  `sigmaTilde`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Hit predicate and counts for a given decoded assignment -/

/-- The walk `x` is hit at step `i` against the assignment `σ`: `0 < i ≤ t`, the edge of the
step-`i` dart is rejected by `σ`, the walk start `x.1` seats the dart's source and reads it as
`σ` does, and the walk endpoint seats the dart's target and reads it as `σ` does. The readings
`opinionAt` come from `sigmaTilde`. This is `hitByEdge` with `popularOpinion` replaced by `σ`. -/
def hitByEdgeOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (x : WalkIndex V d t) (i : ℕ) : Prop :=
  ∃ hpos : 0 < i, ∃ hle : i ≤ t,
    let a := walkStepDart G hreg x i hpos hle
    let e := dartEdge G a
    let endv := walkEndpoint G hreg t x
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

/-- `hitByEdgeOn` is decidable. -/
noncomputable instance hitByEdgeOnDecidable [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (x : WalkIndex V d t) (i : ℕ) :
    Decidable (hitByEdgeOn G hreg t sigmaTilde σ x i) := by
  unfold hitByEdgeOn
  infer_instance

/-- The hit indicator: `1` if `hitByEdgeOn … σ x i` holds, else `0`. -/
noncomputable def NiOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (x : WalkIndex V d t) (i : ℕ) : ℕ :=
  if hitByEdgeOn G hreg t sigmaTilde σ x i then 1 else 0

/-- The number of middle-window steps at which the walk `x` is hit against `σ`. -/
noncomputable def NcountOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (x : WalkIndex V d t) : ℕ :=
  ∑ i ∈ PoweringData.middleWindow t, NiOn G hreg t sigmaTilde σ x i

omit [Fintype V] [Fintype S] in
/-- The hit count `NcountOn … σ x` is positive iff the walk is hit at some middle-window
step. -/
theorem Ncount_pos_iffOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (x : WalkIndex V d t) :
    0 < NcountOn G hreg t sigmaTilde σ x ↔
      ∃ i ∈ PoweringData.middleWindow t, hitByEdgeOn G hreg t sigmaTilde σ x i := by
  rw [NcountOn, Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i, hi, hne⟩
    refine ⟨i, hi, ?_⟩
    by_contra h
    exact hne (by rw [NiOn, ite_eq_right h])
  · rintro ⟨i, hi, hhit⟩
    exact ⟨i, hi, by rw [NiOn, ite_eq_left hhit]; exact one_ne_zero⟩

/-! ## The plurality-assignment objects as instances -/

omit [Fintype V] in
/-- `hitByEdge` is `hitByEdgeOn` at the plurality assignment `popularOpinion`. -/
theorem hitByEdge_eq_on [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) (i : ℕ) :
    hitByEdge G hreg t sigmaTilde x i ↔
      hitByEdgeOn G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) x i :=
  Iff.rfl

omit [Fintype V] in
/-- `Ni` is `NiOn` at the plurality assignment `popularOpinion`. -/
theorem Ni_eq_on [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) (i : ℕ) :
    Ni G hreg t sigmaTilde x i =
      NiOn G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) x i := by
  unfold Ni NiOn
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((hitByEdge_eq_on G hreg t sigmaTilde x i).mp h1) h2
  · exact absurd ((hitByEdge_eq_on G hreg t sigmaTilde x i).mpr h2) h1
  · rfl

omit [Fintype V] in
/-- `Ncount` is `NcountOn` at the plurality assignment `popularOpinion`. -/
theorem Ncount_eq_on [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (x : WalkIndex V d t) :
    Ncount G hreg t sigmaTilde x =
      NcountOn G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) x := by
  unfold Ncount NcountOn
  exact Finset.sum_congr rfl (fun i _ => Ni_eq_on G hreg t sigmaTilde x i)

/-! ## Rejection lemmas for an arbitrary decoded assignment -/

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- If `τ` agrees with the powered value `sigmaTilde center` on the ball around `center`
(`sigmaTilde center j = τ (seat center j)` for all `j`), `z` lies in that ball, and `center`'s
opinion of `z` is `σ z`, then `τ z = σ z`. The version of `witness_value_eq_popular_of_ball_mem`
for an arbitrary assignment `σ`. -/
theorem witness_value_eq_decoder_of_ball_memOn [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (τ : Assignment V S) (center z : V)
    (hagree : ∀ j, sigmaTilde center j = τ (seat G hreg t center j))
    (hz : z ∈ ballFinset G hreg t center)
    (hop : opinionAt G hreg t sigmaTilde center z = σ z) :
    τ z = σ z := by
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

/-- A walk that is hit at some step against any assignment `σ` rejects its powered edge
(`walkRejects G hreg t sigmaTilde x`). The version of `walkRejects_of_hitByEdge` for
arbitrary `σ`. -/
theorem walkRejects_of_hitByEdgeOn [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (x : WalkIndex V d t) {i : ℕ}
    (hhit : hitByEdgeOn G hreg t sigmaTilde σ x i) :
    walkRejects G hreg t sigmaTilde x := by
  classical
  rcases hhit with ⟨hpos, hle, hhit⟩
  set a := walkStepDart G hreg x i hpos hle with ha
  set e := dartEdge G a with he
  set endv := walkEndpoint G hreg t x with hendv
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
      exact witness_value_eq_decoder_of_ball_memOn G hreg t sigmaTilde σ τ x.1 e.fst
        hstart hhit.2.2.2.1 hhit.2.1
    · simp [hb] at hhit
      exact witness_value_eq_decoder_of_ball_memOn G hreg t sigmaTilde σ τ endv e.fst
        hend hhit.2.2.2.1 hhit.2.1
  have hsnd : τ e.snd = σ e.snd := by
    by_cases hb : a.2
    · simp [hb] at hhit
      exact witness_value_eq_decoder_of_ball_memOn G hreg t sigmaTilde σ τ endv e.snd
        hend hhit.2.2.2.2 hhit.2.2.1
    · simp [hb] at hhit
      exact witness_value_eq_decoder_of_ball_memOn G hreg t sigmaTilde σ τ x.1 e.snd
        hstart hhit.2.2.2.2 hhit.2.2.1
  apply hrej
  unfold SatisfiesEdge at hsatisfies ⊢
  rw [← hfst, ← hsnd]
  exact hsatisfies

/-- A walk with a positive hit count against any assignment `σ` rejects its powered edge. -/
theorem walkRejects_of_NcountOn_pos [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (x : WalkIndex V d t)
    (hN : 0 < NcountOn G hreg t sigmaTilde σ x) :
    walkRejects G hreg t sigmaTilde x := by
  obtain ⟨i, _hi, hhit⟩ := (Ncount_pos_iffOn G hreg t sigmaTilde σ x).mp hN
  exact walkRejects_of_hitByEdgeOn G hreg t sigmaTilde σ x hhit

/-- For every assignment `σ`, the probability `Pr[NcountOn σ > 0]` over walks is at most the
fraction of powered edges rejected by `sigmaTilde`. The version of
`prob_Ncount_pos_le_unsatFracOn` for arbitrary `σ`. -/
theorem prob_NcountOn_pos_le_unsatFracOn [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S)
    (hcard : 0 < (walkSpace G hreg t).card) :
    ((((walkSpace G hreg t).filter
        (fun x => 0 < NcountOn G hreg t sigmaTilde σ x)).card : ℝ)) /
        ((walkSpace G hreg t).card : ℝ) ≤
      (power G hreg t).unsatFracOn sigmaTilde := by
  rw [← walkRejectProb_eq_unsatFracOn G hreg t sigmaTilde, walkRejectProb]
  have hsub : (walkSpace G hreg t).filter
      (fun x => 0 < NcountOn G hreg t sigmaTilde σ x) ⊆
      (walkSpace G hreg t).filter (walkRejects G hreg t sigmaTilde) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, walkRejects_of_NcountOn_pos G hreg t sigmaTilde σ x hx.2⟩
  have hcardle :
      ((((walkSpace G hreg t).filter
          (fun x => 0 < NcountOn G hreg t sigmaTilde σ x)).card : ℝ)) ≤
        ((((walkSpace G hreg t).filter
          (walkRejects G hreg t sigmaTilde)).card : ℝ)) := by
    exact_mod_cast Finset.card_le_card hsub
  gcongr

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
