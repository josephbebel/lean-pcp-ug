import Games.MRY.ContrivedPowering

/-!
# The vertex test of the contrived graph powering

Step 3 of the appendix of Moshkovitz–Ramnarayan–Yuen (MRY), "A no-go theorem for derandomized
parallel repetition: beyond Feige–Kilian". In the powered graph, `poweredCenterValid` records
whether a super-label is valid at one center, and an invalid center rejects every length-two walk
starting there. This file proves the normalized form of that step: the fraction of invalid centers
is at most the rejected-edge fraction of the powered graph
(`poweredAssignment_unsatFracOn_ge_invalidCenterFrac`). It also shows that a valid center of the
occurrence-support graph satisfies the corresponding source edge. It does not identify an arbitrary
decoded read assignment with the center labels; that source-to-center consistency is a separate
step.
-/

namespace Games.MRY

open PCP
open PCP.Dinur
open PCP.Dinur.ConstraintGraph
open PCP.Dinur.ConstraintGraph.MultisetPowering

noncomputable section

/-! ### The fixed-center vertex test

`BallAlphabet` has a fixed capacity, so a short ball is padded by repeating its
center in `seat`.  A super-label therefore represents an assignment on
the ball only when repeated seats receive the same value. -/

/-- The assignment on the radius-2 ball around `u` read off the super-label `τ u`: a ball vertex
`z` gets the value of `τ u` at some seat holding `z` (chosen by `Classical.choose`), and vertices
outside the ball get an arbitrary value. -/
def centerBallAssignment
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u : V)
    (τ : Assignment V (BallAlphabet (S := S) d 2)) :
    Assignment V S :=
  fun z =>
    if hz : z ∈ ballFinset G hreg 2 u then
      τ u (Classical.choose (seat_surjOn_ball G hreg 2 u hz))
    else
      Classical.choice (inferInstance : Nonempty S)

/-- The super-label `τ u` is consistent: seats of the radius-2 ball around `u` that hold the same
vertex receive the same value. -/
def centerBallConsistent
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u : V)
    (τ : Assignment V (BallAlphabet (S := S) d 2)) : Prop :=
  ∀ i j, seat G hreg 2 u i = seat G hreg 2 u j → τ u i = τ u j

/-- The vertex test at center `u` accepts: `τ u` is consistent and the assignment
`centerBallAssignment` it induces satisfies the constraints on the radius-2 ball around `u`
(in the sense of `onBallSatisfies`). -/
def centerVertexValid
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u : V)
    (τ : Assignment V (BallAlphabet (S := S) d 2)) : Prop :=
  centerBallConsistent G hreg u τ ∧
    onBallSatisfies G hreg 2 u u (centerBallAssignment G hreg u τ)

theorem centerBallAssignment_seat
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u : V)
    (τ : Assignment V (BallAlphabet (S := S) d 2))
    (i : Fin (ballCap d 2)) :
    centerBallAssignment G hreg u τ (seat G hreg 2 u i) =
      τ u (Classical.choose (seat_surjOn_ball G hreg 2 u
        (seat_mem_ballFinset G hreg 2 u i))) := by
  simp [centerBallAssignment, seat_mem_ballFinset]

theorem centerBallAssignment_seat_eq_label_of_consistent
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (u : V)
    (τ : Assignment V (BallAlphabet (S := S) d 2))
    (hcons : centerBallConsistent G hreg u τ)
    (i : Fin (ballCap d 2)) :
    centerBallAssignment G hreg u τ (seat G hreg 2 u i) = τ u i := by
  rw [centerBallAssignment_seat]
  apply hcons
  exact Classical.choose_spec (seat_surjOn_ball G hreg 2 u
    (seat_mem_ballFinset G hreg 2 u i))

/-- The vertex test at `u` accepts exactly when `τ` is a valid powered label at `u`. -/
theorem centerVertexValid_iff_poweredCenterValid
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Nonempty S]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (τ : Assignment V (BallAlphabet (S := S) d 2)) (u : V) :
    centerVertexValid G hreg u τ ↔
      poweredCenterValid G hreg τ u := by
  constructor
  · rintro ⟨hcons, hlocal⟩
    refine ⟨centerBallAssignment G hreg u τ, ?_, hlocal⟩
    intro i
    exact (centerBallAssignment_seat_eq_label_of_consistent
      G hreg u τ hcons i).symm
  · rintro ⟨ω, hpin, hlocal⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      calc
        τ u i = ω (seat G hreg 2 u i) := hpin i
        _ = ω (seat G hreg 2 u j) := by rw [hij]
        _ = τ u j := (hpin j).symm
    · intro r hfst hsnd
      have hfst' : (occAt G r).fst ∈ ballFinset G hreg 2 u := by
        rcases Finset.mem_union.mp hfst with h | h <;> exact h
      have hsnd' : (occAt G r).snd ∈ ballFinset G hreg 2 u := by
        rcases Finset.mem_union.mp hsnd with h | h <;> exact h
      let ifst := Classical.choose (seat_surjOn_ball G hreg 2 u hfst')
      let isnd := Classical.choose (seat_surjOn_ball G hreg 2 u hsnd')
      have hifst : seat G hreg 2 u ifst = (occAt G r).fst :=
        Classical.choose_spec (seat_surjOn_ball G hreg 2 u hfst')
      have hisnd : seat G hreg 2 u isnd = (occAt G r).snd :=
        Classical.choose_spec (seat_surjOn_ball G hreg 2 u hsnd')
      have hωfst :
          centerBallAssignment G hreg u τ (occAt G r).fst =
            ω (occAt G r).fst := by
        calc
          centerBallAssignment G hreg u τ (occAt G r).fst = τ u ifst := by
            simp [centerBallAssignment, hfst', ifst]
          _ = ω (seat G hreg 2 u ifst) := hpin ifst
          _ = ω (occAt G r).fst := by rw [hifst]
      have hωsnd :
          centerBallAssignment G hreg u τ (occAt G r).snd =
            ω (occAt G r).snd := by
        calc
          centerBallAssignment G hreg u τ (occAt G r).snd = τ u isnd := by
            simp [centerBallAssignment, hsnd', isnd]
          _ = ω (seat G hreg 2 u isnd) := hpin isnd
          _ = ω (occAt G r).snd := by rw [hisnd]
      have hsat := hlocal r (Finset.mem_union_left _ hfst')
        (Finset.mem_union_left _ hsnd')
      change SatisfiesEdge ω (occAt G r) at hsat
      change SatisfiesEdge
        (centerBallAssignment G hreg u τ) (occAt G r)
      unfold SatisfiesEdge at hsat ⊢
      rw [hωfst, hωsnd]
      exact hsat

/-- If the vertex test accepts at a local vertex `x` of the gadget for occurrence `r`, then the
induced ball assignment satisfies the completed gadget of `r`. -/
theorem occurrenceVertexTestValid_implies_completedGadget_satisfies
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : occurrenceLocalVertex G r)
    (hvalid :
      centerVertexValid (occurrenceSupportRegularizedCompleteCompose G)
        hreg x.1 τ) :
    (occurrenceSupportCompletedGadget G r).Satisfies
      (centerBallAssignment
        (occurrenceSupportRegularizedCompleteCompose G) hreg x.1 τ) := by
  let R := occurrenceSupportRegularizedCompleteCompose G
  let ω : Assignment (occurrenceSupportVertex G) (Fin 8) :=
    centerBallAssignment R hreg x.1 τ
  have hvalid' : onBallSatisfies R hreg 2 x.1 x.1 ω := by
    simpa [ω, centerVertexValid, R] using hvalid.2
  intro e he
  have heR : e ∈ R.edges :=
    mem_occurrenceSupportRegularizedCompleteCompose_of_local_edge G r he
  have hmem : e ∈ occList R := by
    unfold occList
    exact Multiset.mem_toList.mpr heR
  obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
  have hoc : occAt R q = e := hq
  have hball :=
    occurrenceSupportRegularizedCompleteCompose_gadget_endpoints_in_ball
      G r hreg x he
  have hfst : (occAt R q).fst ∈ ballFinset R hreg 2 x.1 := by
    rw [hoc]
    exact hball.1
  have hsnd : (occAt R q).snd ∈ ballFinset R hreg 2 x.1 := by
    rw [hoc]
    exact hball.2
  simpa [hoc, ω] using
    hvalid' q (Finset.mem_union_left _ hfst) (Finset.mem_union_left _ hsnd)

/-- If the vertex test accepts at a local vertex of the gadget for occurrence `r`, then the decoded
assignment satisfies the source edge of `r`. -/
theorem occurrenceVertexTestValid_yields_source_edge_satisfies
    {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    [Nonempty S]
    (G : ConstraintGraph V S) (r : Occ G) {d : ℕ}
    (hreg :
      (occurrenceSupportRegularizedCompleteCompose G).IsRegular d)
    (τ : Assignment (occurrenceSupportVertex G)
      (BallAlphabet (S := Fin 8) d 2))
    (x : occurrenceLocalVertex G r)
    (hvalid :
      centerVertexValid (occurrenceSupportRegularizedCompleteCompose G)
        hreg x.1 τ) :
    SatisfiesEdge
      (LongCode.occDecodeVal G
        (occurrenceSupportExtendAssignment G
          (centerBallAssignment
            (occurrenceSupportRegularizedCompleteCompose G) hreg x.1 τ)))
      (LongCode.occEdge G r) := by
  have hcomp := occurrenceVertexTestValid_implies_completedGadget_satisfies
    G r hreg τ x hvalid
  have hraw :
      (LongCode.occGadgetGraph G r).Satisfies
        (occurrenceSupportExtendAssignment G
          (centerBallAssignment
            (occurrenceSupportRegularizedCompleteCompose G) hreg x.1 τ)) :=
    occurrenceSupportRaw_satisfies_of_completed G r _ hcomp
  exact occurrenceGadget_satisfies_implies_decoded_edge_satisfies G r _ hraw

/-- If every center in `bad` is invalid for `τ`, then `|bad| / |V|` is at most the fraction of
edges of the two-step power of `G` that `τ` rejects (for `d`-regular `G` with `0 < d`). -/
theorem poweredAssignment_unsatFracOn_ge_invalidCenterFrac
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty V]
    (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hd : 0 < d)
    (τ : Assignment V (BallAlphabet (S := S) d 2))
    (bad : Finset V)
    (hbad : ∀ u ∈ bad, ¬ poweredCenterValid G hreg τ u) :
    (bad.card : ℝ) / (Fintype.card V : ℝ) ≤
      (power G hreg 2).unsatFracOn τ := by
  have hcount :=
    poweredAssignment_unsatCount_ge_invalidCenters G hreg τ bad hbad
  have hV : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hPN : 0 < (power G hreg 2).numEdges := by
    rw [numEdges_power G hreg 2]
    exact Nat.mul_pos (Fintype.card_pos : 0 < Fintype.card V) (Nat.pow_pos hd)
  have hP : 0 < ((power G hreg 2).numEdges : ℝ) := by
    exact_mod_cast hPN
  have hcountR :
      (bad.card : ℝ) * (d : ℝ) ^ 2 ≤
        ((power G hreg 2).unsatCount τ : ℝ) := by
    exact_mod_cast hcount
  unfold ConstraintGraph.unsatFracOn
  apply (div_le_div_iff₀ hV hP).2
  have hmul :
      (bad.card : ℝ) * (d : ℝ) ^ 2 * (Fintype.card V : ℝ) ≤
        ((power G hreg 2).unsatCount τ : ℝ) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hcountR hV.le
  rw [numEdges_power G hreg 2]
  norm_num [Nat.cast_mul, Nat.cast_pow]
  calc
    (bad.card : ℝ) * ((Fintype.card V : ℝ) * (d : ℝ) ^ 2) =
        (bad.card : ℝ) * (d : ℝ) ^ 2 * (Fintype.card V : ℝ) := by ring
    _ ≤ ((power G hreg 2).unsatCount τ : ℝ) * (Fintype.card V : ℝ) := hmul

end
end Games.MRY
