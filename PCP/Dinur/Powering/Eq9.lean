import PCP.Dinur.Powering.ReadProb
import PCP.Dinur.SelfLoop.Powering

/-!
# Loop mixture and window comparison for the occurrence walk (Dinur, equations (9)–(10))

Part of the first-moment estimate in the proof of the amplification lemma of I. Dinur, *The PCP
theorem by gap amplification* (§6). The lazy self-loop walk of `PCP.Dinur.SelfLoop.WalkModel` and
`PCP.Dinur.SelfLoop.Powering` (`selfLoopReadProb`, `selfLoopBridge_general_of_pt`,
`selfLoop_eq9_count_bounds_anchor_v3`) has its counterpart here for the occurrence (dart) walk of
`PCP.Dinur.Powering.Multiset`, with the reading probabilities of `PCP.Dinur.Powering.ReadProb`
(`readProbOcc`, `readProbSeatedOcc`, `inv_card_le_readProbOcc_popular`).

The two models differ as follows.

* In the lazy model, `selfLoopReadProb p k m a` is defined as a binomial mixture, so the
  mixture identity holds by definition.
* Here `readProbOcc` is the uniform dart-walk probability, with self-loops present as edges,
  and the binomial mixture is a counting identity. Mark one loop dart at each vertex
  (`loopDartAt`, which exists by `HasSelfLoops`). A length-`ℓ` dart walk splits into its
  stay/move pattern (whether each step takes the marked loop dart) and a walk on the `d − 1`
  non-marked darts. The number of moves is `Binomial(ℓ, p)` with `p = 1 − 1/d`, and the
  reading probability `readProbCondOcc` of the walk on non-marked darts takes the place of the
  lazy mixture weight.

## Main results

* `readProbOcc_eq_condMixture` (equation (10)):
  `readProbOcc ℓ m a = ∑_{k ≤ ℓ} binomPMF ℓ p k · readProbCondOcc k m a`, and its seated
  version `readProbSeatedOcc_eq_condSeatedMixture`.
* `readProbOcc_general_bridge_of_pt`: from Lemma 6.4's pointwise binomial ratio, the reading
  probabilities at two lengths within `√n` of each other are comparable up to a Chebyshev tail.
* `readProbOcc_anchor_bridge` (equation (9) at the popular opinion):
  `τ/(2|S|) ≤ readProbOcc n m (popularOpinion … m)` when `n` is within `√n` of `ballRadius t`,
  under the constant-choice hypothesis `hS`.
* `readProbSeatedOcc_ge_sub_moveTail`: the seated reading probability is at least the
  unrestricted one minus a Chebyshev tail on the number of moves.
* `eq9_anchor_uniform`: one constant `τ` from Lemma 6.4 gives the seated count bounds
  `(τ/(4|S|)) · d^{…}` for the prefix and suffix of every middle index `i`.

The counting identities rest on `genReadCountP_eq_sum_choose` (induction on the length, peeling
the first step, with Pascal's rule) and on `condWalkEnd_eq_walkEnd`; the analytic steps follow
the corresponding lazy-model proofs.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## The move probability `p = 1 − 1/d = (d−1)/d` -/

/-- The **move probability** `p = 1 − 1/d = (d−1)/d`: a uniform step at a vertex takes the marked
loop dart (stay) with probability `1/d` and one of the other `d−1` darts (move) with
probability `p`. -/
noncomputable def moveProb (d : ℕ) : ℝ := 1 - 1 / (d : ℝ)

theorem moveProb_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ moveProb d := by
  unfold moveProb
  have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have : (1 : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

theorem moveProb_le_one {d : ℕ} (hd : 0 < d) : moveProb d ≤ 1 := by
  unfold moveProb
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  linarith

theorem moveProb_pos {d : ℕ} (hd2 : 2 ≤ d) : 0 < moveProb d := by
  unfold moveProb
  have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have : (1 : ℝ) / (d : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

theorem moveProb_lt_one {d : ℕ} (hd : 0 < d) : moveProb d < 1 := by
  unfold moveProb
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  linarith

/-! ## The marked loop dart -/

omit [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S] in
/-- If `v` has a loop edge in `G`, there is an edge occurrence `r` whose stored labelled edge has
both endpoints equal to `v`. -/
theorem exists_loop_occ (G : ConstraintGraph V S) (v : V)
    (h : ∃ e ∈ G.edges, e.fst = v ∧ e.snd = v) :
    ∃ r : Occ G, (occAt G r).fst = v ∧ (occAt G r).snd = v := by
  obtain ⟨e, he, hf, hs⟩ := h
  have hmem : e ∈ occList G := by
    unfold occList; exact Multiset.mem_toList.mpr he
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
  have hoc : occAt G r = e := hr
  refine ⟨r, ?_, ?_⟩ <;> rw [hoc] <;> assumption

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- Each vertex has an **outgoing loop dart** (a dart whose target is the source):
the `true`-orientation of one of its loop occurrences. -/
theorem exists_loop_outdart (G : ConstraintGraph V S) {d : ℕ} (_hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (v : V) :
    ∃ a : OutgoingDart G v, dartTgt G a.1 = v := by
  obtain ⟨r, hf, hs⟩ := exists_loop_occ G v (hloops v)
  refine ⟨⟨(r, true), ?_⟩, ?_⟩
  · rw [dartSrc_true]; exact hf
  · rw [dartTgt_true]; exact hs

/-- **The marked loop dart** at `v`: the index in `Fin d`, under the regularity enumeration of
the outgoing darts at `v`, of one chosen outgoing loop dart. Taking it keeps the walk at `v`
(`loopDartAt_tgt`). -/
noncomputable def loopDartAt (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (v : V) : Fin d :=
  outgoingDartFinEquiv G hreg v (exists_loop_outdart G hreg hloops v).choose

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **Position invariance of the marked loop step.**  Taking the marked loop dart at
`v` returns to `v`: `dartTgt (dartAt v (loopDartAt v)) = v`. -/
theorem loopDartAt_tgt (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (v : V) :
    dartTgt G (dartAt G hreg v (loopDartAt G hreg hloops v)) = v := by
  unfold loopDartAt dartAt
  rw [Equiv.symm_apply_apply]
  exact (exists_loop_outdart G hreg hloops v).choose_spec

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- A self-loop contributes two outgoing darts (`(r,true)` and `(r,false)`), so a nonempty
regular graph with self-loops has degree `≥ 2`. -/
theorem two_le_d_of_loop (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) [Nonempty V] : 2 ≤ d := by
  classical
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨r, hf, hs⟩ := exists_loop_occ G v (hloops v)
  set a1 : OutgoingDart G v := ⟨(r, true), by rw [dartSrc_true]; exact hf⟩ with ha1
  set a2 : OutgoingDart G v := ⟨(r, false), by rw [dartSrc_false]; exact hs⟩ with ha2
  have hne : a1 ≠ a2 := by
    intro h
    rw [ha1, ha2, Subtype.mk_eq_mk] at h
    exact (by decide : (true : Bool) ≠ false) (Prod.ext_iff.mp h).2
  have h1 : 1 < Fintype.card (OutgoingDart G v) :=
    Fintype.one_lt_card_iff.mpr ⟨a1, a2, hne⟩
  rw [card_outgoingDart, hreg v] at h1
  omega

/-! ## The `(d−1)`-ary conditional (moving) walk -/

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- There are exactly `d − 1` non-marked darts at each vertex. -/
theorem card_ne_loopDart (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (v : V) :
    Fintype.card {i : Fin d // i ≠ loopDartAt G hreg hloops v} = d - 1 := by
  classical
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- **The `j`-th non-marked dart** at `v`: an injection `Fin (d−1) → Fin d` whose image is the
set of dart indices other than `loopDartAt`; these are the move choices of the conditional
walk. -/
noncomputable def condDartAt (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (v : V) (j : Fin (d - 1)) : Fin d :=
  ((Fintype.equivFinOfCardEq (card_ne_loopDart G hreg hloops v)).symm j).1

/-- **Endpoint of the conditional (moving) walk.** The same recursion as `walkEnd`, but each
step takes one of the `d−1` non-marked darts (`condDartAt`). Stay steps along the marked loop do
not change the position (`loopDartAt_tgt`), so they are omitted. -/
noncomputable def condWalkEnd (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) : (k : ℕ) → V → (Fin k → Fin (d - 1)) → V
  | 0, u, _ => u
  | k + 1, u, ch =>
      let a := dartAt G hreg u (condDartAt G hreg hloops u (ch 0))
      condWalkEnd G hreg hloops k (dartTgt G a) (fun j : Fin k => ch (Fin.succ j))

/-- **Conditional reading count**: the number of move sequences `Fin k → Fin (d−1)` from `m`
whose conditional endpoint `w` has `opinionAt w m = a`. It is the numerator of the lazy
mixture weight in the occurrence model. -/
noncomputable def readCountCondOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (d - 1))).filter
    (fun ch => opinionAt G hreg t sigmaTilde (condWalkEnd G hreg hloops k m ch) m = a)).card

omit [Fintype V] [Fintype S] in
/-- The conditional reading count never exceeds the number `(d−1)ᵏ` of length-`k`
move choice sequences. -/
theorem readCountCondOcc_le [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S) :
    readCountCondOcc G hreg hloops t sigmaTilde k m a ≤ (d - 1) ^ k := by
  unfold readCountCondOcc
  calc ((Finset.univ : Finset (Fin k → Fin (d - 1))).filter _).card
      ≤ (Finset.univ : Finset (Fin k → Fin (d - 1))).card := Finset.card_filter_le _ _
    _ = (d - 1) ^ k := by rw [Finset.card_univ]; simp

/-- **Conditional reading probability** `readCountCondOcc … k m a / (d−1)ᵏ`: the mixture weight
of the occurrence model, in the role of the lazy `readProb j m a`. -/
noncomputable def readProbCondOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S) : ℝ :=
  (readCountCondOcc G hreg hloops t sigmaTilde k m a : ℝ) / ((d - 1 : ℕ) : ℝ) ^ k

omit [Fintype V] [Fintype S] in
/-- The conditional reading probability is nonnegative. -/
theorem readProbCondOcc_nonneg [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S) :
    0 ≤ readProbCondOcc G hreg hloops t sigmaTilde k m a := by
  unfold readProbCondOcc
  apply div_nonneg
  · exact_mod_cast Nat.zero_le _
  · positivity

omit [Fintype V] [Fintype S] in
/-- The conditional reading probability is at most `1` (for `2 ≤ d`). -/
theorem readProbCondOcc_le_one [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S) :
    readProbCondOcc G hreg hloops t sigmaTilde k m a ≤ 1 := by
  unfold readProbCondOcc
  have hd1 : 0 < d - 1 := by omega
  have hpos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) ^ k := by
    have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd1
    positivity
  rw [div_le_one hpos]
  calc (readCountCondOcc G hreg hloops t sigmaTilde k m a : ℝ)
      ≤ (((d - 1) ^ k : ℕ) : ℝ) := by
        exact_mod_cast readCountCondOcc_le G hreg hloops t sigmaTilde k m a
    _ = ((d - 1 : ℕ) : ℝ) ^ k := by rw [Nat.cast_pow]

/-! ## The seated conditional walk (the ball restriction of Dinur's Definition 6.1) -/

/-- **Seated conditional reading count.** As `readCountCondOcc`, counting only move sequences
whose conditional endpoint `w` also seats `m`, i.e. `m ∈ ballFinset t w`. -/
noncomputable def readCountCondSeatedOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (d - 1))).filter
    (fun ch => opinionAt G hreg t sigmaTilde (condWalkEnd G hreg hloops k m ch) m = a ∧
      m ∈ ballFinset G hreg t (condWalkEnd G hreg hloops k m ch))).card

/-- **Seated conditional reading probability** `readCountCondSeatedOcc … k m a / (d−1)ᵏ`. -/
noncomputable def readProbCondSeatedOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S) : ℝ :=
  (readCountCondSeatedOcc G hreg hloops t sigmaTilde k m a : ℝ) / ((d - 1 : ℕ) : ℝ) ^ k

omit [Fintype V] [Fintype S] in
/-- The ball-seated conditional reading probability is nonnegative. -/
theorem readProbCondSeatedOcc_nonneg [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S) :
    0 ≤ readProbCondSeatedOcc G hreg hloops t sigmaTilde k m a := by
  unfold readProbCondSeatedOcc
  apply div_nonneg
  · exact_mod_cast Nat.zero_le _
  · positivity

/-! ## Generic reading counts and the counting identity

The counting identity behind equation (10) is proved for a **generic reading count**
`genReadCountP Q start read ℓ a`, which (a) separates the walk's start vertex from the vertex
`read` whose opinion is read, so that removing the first step changes the start but not `read`,
and (b) carries an endpoint predicate `Q : V → Prop`. The plain and seated counts are the
instances `Q = fun _ => True` and `Q = fun w => m ∈ ballFinset t w`.

The identity is `genReadCountP_eq_sum_choose`:
`genReadCountP Q start read ℓ a = ∑_{k≤ℓ} C(ℓ,k) · genCondReadCountP Q start read k a`,
proved by induction on `ℓ` from the first-step recursions (`genReadCountP_succ`,
`genCondReadCountP_succ`) and Pascal's rule (`pascalSum`). Dividing by `dˡ` and rewriting with
`binomPMF_moveProb_eq` gives the probability mixture. -/

/-- **First-choice split of a filtered choice-count.**  A length-`ℓ+1` choice sequence
`Fin (ℓ+1) → Fin D` splits into its head `h : Fin D` and tail; if the filter predicate `P`
factors through the head as `P'`, the count splits as a sum over the head. -/
theorem card_filter_succ_split {ℓ D : ℕ}
    (P : (Fin (ℓ + 1) → Fin D) → Prop) [DecidablePred P]
    (P' : Fin D → (Fin ℓ → Fin D) → Prop) [∀ h, DecidablePred (P' h)]
    (hP : ∀ (h : Fin D) (tl : Fin ℓ → Fin D), P (prependChoice h tl) ↔ P' h tl) :
    ((Finset.univ : Finset (Fin (ℓ + 1) → Fin D)).filter P).card =
      ∑ h : Fin D, ((Finset.univ : Finset (Fin ℓ → Fin D)).filter (P' h)).card := by
  classical
  rw [Finset.card_filter]
  rw [← Equiv.sum_comp (choiceSuccEquiv (n := ℓ) (d := D)).symm
        (fun c => if P c then (1 : ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun tl _ => ?_
  have hsymm : (choiceSuccEquiv (n := ℓ) (d := D)).symm (h, tl) = prependChoice h tl := rfl
  rw [hsymm]
  by_cases hh : P' h tl
  · rw [ite_eq_left ((hP h tl).mpr hh), ite_eq_left hh]
  · rw [ite_eq_right (fun hp => hh ((hP h tl).mp hp)), ite_eq_right hh]

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **Loop/move split of a sum over `Fin d`.**  A sum over all `d` outgoing dart indices at
`start` splits into the marked loop dart (`loopDartAt`) and the `d−1` non-marked
(move) darts (`condDartAt`). -/
theorem fin_d_loop_split {M : Type*} [AddCommMonoid M] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (start : V) (F : Fin d → M) :
    (∑ h : Fin d, F h) =
      F (loopDartAt G hreg hloops start) +
        ∑ j : Fin (d - 1), F (condDartAt G hreg hloops start j) := by
  classical
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) F
        (Finset.mem_univ (loopDartAt G hreg hloops start))]
  congr 1
  rw [← Finset.filter_ne' (Finset.univ : Finset (Fin d)) (loopDartAt G hreg hloops start)]
  rw [Finset.sum_subtype
        (p := fun x : Fin d => x ≠ loopDartAt G hreg hloops start)
        (Finset.univ.filter (fun x : Fin d => x ≠ loopDartAt G hreg hloops start))
        (fun x => by simp) F]
  rw [← Equiv.sum_comp
        (Fintype.equivFinOfCardEq (card_ne_loopDart G hreg hloops start)).symm
        (fun i : {x : Fin d // x ≠ loopDartAt G hreg hloops start} => F i.1)]
  rfl

/-- Generic reading count: the number of dart sequences `Fin ℓ → Fin d` from `start` whose
endpoint `w` satisfies `opinionAt w read = a` and `Q w`. -/
noncomputable def genReadCountP [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (Q : V → Prop) [DecidablePred Q] (start read : V) (ℓ : ℕ) (a : S) : ℕ :=
  ((Finset.univ : Finset (Fin ℓ → Fin d)).filter
    (fun c => opinionAt G hreg t sigmaTilde (walkEnd G hreg ℓ start c) read = a ∧
      Q (walkEnd G hreg ℓ start c))).card

/-- Generic conditional reading count: the number of move sequences `Fin k → Fin (d−1)` from
`start` whose conditional endpoint `w` satisfies `opinionAt w read = a` and `Q w`. -/
noncomputable def genCondReadCountP [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (Q : V → Prop) [DecidablePred Q] (start read : V) (k : ℕ) (a : S) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (d - 1))).filter
    (fun ch => opinionAt G hreg t sigmaTilde (condWalkEnd G hreg hloops k start ch) read = a ∧
      Q (condWalkEnd G hreg hloops k start ch))).card

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The length-`0` conditional walk stays put. -/
@[simp] theorem condWalkEnd_zero (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (u : V) (ch : Fin 0 → Fin (d - 1)) :
    condWalkEnd G hreg hloops 0 u ch = u := rfl

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- One-step unfolding of the conditional walk endpoint. -/
@[simp] theorem condWalkEnd_succ (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) (k : ℕ) (u : V) (ch : Fin (k + 1) → Fin (d - 1)) :
    condWalkEnd G hreg hloops (k + 1) u ch =
      condWalkEnd G hreg hloops k
        (dartTgt G (dartAt G hreg u (condDartAt G hreg hloops u (ch 0))))
        (fun j : Fin k => ch (Fin.succ j)) := rfl

omit [Fintype V] [Fintype S] in
/-- **First-step recursion for the generic conditional count.** The first move is one of the
`d−1` non-marked darts. -/
theorem genCondReadCountP_succ [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (Q : V → Prop) [DecidablePred Q] (start read : V) (k : ℕ) (a : S) :
    genCondReadCountP G hreg hloops t sigmaTilde Q start read (k + 1) a =
      ∑ j : Fin (d - 1),
        genCondReadCountP G hreg hloops t sigmaTilde Q
          (dartTgt G (dartAt G hreg start (condDartAt G hreg hloops start j))) read k a := by
  classical
  unfold genCondReadCountP
  refine card_filter_succ_split _ _ fun j tl => ?_
  simp only [condWalkEnd_succ, prependChoice_zero, prependChoice_succ]

omit [Fintype V] [Fintype S] in
/-- **First-step recursion for the generic count.** The first step is either the marked loop
dart (stay, start vertex unchanged) or one of the `d−1` non-marked darts. -/
theorem genReadCountP_succ [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (Q : V → Prop) [DecidablePred Q] (start read : V) (ℓ : ℕ) (a : S) :
    genReadCountP G hreg t sigmaTilde Q start read (ℓ + 1) a =
      genReadCountP G hreg t sigmaTilde Q start read ℓ a +
        ∑ j : Fin (d - 1),
          genReadCountP G hreg t sigmaTilde Q
            (dartTgt G (dartAt G hreg start (condDartAt G hreg hloops start j))) read ℓ a := by
  classical
  have hsum : genReadCountP G hreg t sigmaTilde Q start read (ℓ + 1) a =
      ∑ h : Fin d, genReadCountP G hreg t sigmaTilde Q
        (dartTgt G (dartAt G hreg start h)) read ℓ a := by
    unfold genReadCountP
    refine card_filter_succ_split _ _ fun h tl => ?_
    simp only [walkEnd_succ, prependChoice_zero, prependChoice_succ]
  rw [hsum, fin_d_loop_split G hreg hloops start
      (fun h => genReadCountP G hreg t sigmaTilde Q (dartTgt G (dartAt G hreg start h)) read ℓ a)]
  simp only [loopDartAt_tgt]

omit [Fintype V] [Fintype S] in
/-- **Base case of the counting identity.** A length-`0` walk does not move, so the plain and
conditional counts coincide (both are the indicator of `opinionAt start read = a ∧ Q start`). -/
theorem genReadCountP_zero_eq [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (Q : V → Prop) [DecidablePred Q] (start read : V) (a : S) :
    genReadCountP G hreg t sigmaTilde Q start read 0 a =
      genCondReadCountP G hreg hloops t sigmaTilde Q start read 0 a := by
  classical
  unfold genReadCountP genCondReadCountP
  simp only [walkEnd_zero, condWalkEnd_zero]
  by_cases hP : opinionAt G hreg t sigmaTilde start read = a ∧ Q start
  · simp [hP]
  · simp [hP]

/-- **Pascal-rule summation identity.**  For any `F : ℕ → ℕ`,
`∑_{k≤ℓ} C(ℓ,k) F k + ∑_{k≤ℓ} C(ℓ,k) F(k+1) = ∑_{k≤ℓ+1} C(ℓ+1,k) F k`. -/
theorem pascalSum (F : ℕ → ℕ) (ℓ : ℕ) :
    (∑ k ∈ Finset.range (ℓ + 1), ℓ.choose k * F k) +
        (∑ k ∈ Finset.range (ℓ + 1), ℓ.choose k * F (k + 1)) =
      ∑ k ∈ Finset.range (ℓ + 2), (ℓ + 1).choose k * F k := by
  have hR : (∑ k ∈ Finset.range (ℓ + 2), (ℓ + 1).choose k * F k)
      = (∑ k ∈ Finset.range (ℓ + 1), ℓ.choose k * F (k + 1))
        + (∑ k ∈ Finset.range ℓ, ℓ.choose (k + 1) * F (k + 1)) + F 0 := by
    rw [Finset.sum_range_succ' (fun k => (ℓ + 1).choose k * F k) (ℓ + 1)]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, one_mul, add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    congr 1
    rw [Finset.sum_range_succ (fun k => ℓ.choose (k + 1) * F (k + 1)) ℓ]
    simp [Nat.choose_succ_self]
  have hA : (∑ k ∈ Finset.range (ℓ + 1), ℓ.choose k * F k)
      = (∑ k ∈ Finset.range ℓ, ℓ.choose (k + 1) * F (k + 1)) + F 0 := by
    rw [Finset.sum_range_succ' (fun k => ℓ.choose k * F k) ℓ]
    simp
  rw [hR, hA]; ring

omit [Fintype V] [Fintype S] in
/-- **The counting identity behind equation (10).** A length-`ℓ` dart walk from `start`
splits by its stay/move pattern: for each `k`, the `C(ℓ,k)` patterns with `k` moves contribute
the length-`k` conditional count, so
`genReadCountP Q start read ℓ a = ∑_{k≤ℓ} C(ℓ,k) · genCondReadCountP Q start read k a`. Proved by
induction on `ℓ` from the two first-step recursions and Pascal's rule. -/
theorem genReadCountP_eq_sum_choose [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (Q : V → Prop) [DecidablePred Q] (read : V) (a : S) :
    ∀ (ℓ : ℕ) (start : V),
      genReadCountP G hreg t sigmaTilde Q start read ℓ a =
        ∑ k ∈ Finset.range (ℓ + 1), ℓ.choose k *
          genCondReadCountP G hreg hloops t sigmaTilde Q start read k a := by
  intro ℓ
  induction ℓ with
  | zero =>
      intro start
      rw [Finset.sum_range_one, Nat.choose_zero_right, one_mul]
      exact genReadCountP_zero_eq G hreg hloops t sigmaTilde Q start read a
  | succ ℓ ih =>
      intro start
      rw [genReadCountP_succ G hreg hloops t sigmaTilde Q start read ℓ a, ih start]
      have h2 : (∑ j : Fin (d - 1),
            genReadCountP G hreg t sigmaTilde Q
              (dartTgt G (dartAt G hreg start (condDartAt G hreg hloops start j))) read ℓ a)
          = ∑ j : Fin (d - 1), ∑ k ∈ Finset.range (ℓ + 1), ℓ.choose k *
              genCondReadCountP G hreg hloops t sigmaTilde Q
                (dartTgt G (dartAt G hreg start (condDartAt G hreg hloops start j))) read k a :=
        Finset.sum_congr rfl fun j _ =>
          ih (dartTgt G (dartAt G hreg start (condDartAt G hreg hloops start j)))
      rw [h2]
      have hswap : (∑ j : Fin (d - 1), ∑ k ∈ Finset.range (ℓ + 1), ℓ.choose k *
              genCondReadCountP G hreg hloops t sigmaTilde Q
                (dartTgt G (dartAt G hreg start (condDartAt G hreg hloops start j))) read k a)
          = ∑ k ∈ Finset.range (ℓ + 1), ℓ.choose k *
              genCondReadCountP G hreg hloops t sigmaTilde Q start read (k + 1) a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        exact (genCondReadCountP_succ G hreg hloops t sigmaTilde Q start read k a).symm
      rw [hswap]
      exact pascalSum
        (fun k => genCondReadCountP G hreg hloops t sigmaTilde Q start read k a) ℓ

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- **The conditional walk embeds as a dart walk.**  Each conditional step takes a
non-marked dart of `G` (`condDartAt`), so the length-`k` conditional endpoint equals the
endpoint of a length-`k` dart-choice sequence. -/
theorem condWalkEnd_eq_walkEnd (G : ConstraintGraph V S) {d : ℕ} (hreg : G.IsRegular d)
    (hloops : G.HasSelfLoops) :
    ∀ (k : ℕ) (start : V) (ch : Fin k → Fin (d - 1)),
      ∃ c : Fin k → Fin d, condWalkEnd G hreg hloops k start ch = walkEnd G hreg k start c := by
  intro k
  induction k with
  | zero => intro start ch; exact ⟨fun i => Fin.elim0 i, rfl⟩
  | succ k ih =>
      intro start ch
      obtain ⟨c', hc'⟩ :=
        ih (dartTgt G (dartAt G hreg start (condDartAt G hreg hloops start (ch 0))))
          (fun j : Fin k => ch (Fin.succ j))
      refine ⟨prependChoice (condDartAt G hreg hloops start (ch 0)) c', ?_⟩
      rw [condWalkEnd_succ, hc', walkEnd_succ]
      simp only [prependChoice_zero, prependChoice_succ]

/-- **Folding `binomPMF` at the move probability.**  For `2 ≤ d`, `k ≤ ℓ` and
`p = moveProb d = (d−1)/d`, `binomPMF ℓ p k = C(ℓ,k)·(d−1)^k / dᵏ⁺⁽ˡ⁻ᵏ⁾ = C(ℓ,k)·(d−1)^k / dˡ`. -/
theorem binomPMF_moveProb_eq {d : ℕ} (hd2 : 2 ≤ d) {ℓ k : ℕ} (hkl : k ≤ ℓ) :
    Binomial.binomPMF ℓ (moveProb d) k =
      (ℓ.choose k : ℝ) * ((d - 1 : ℕ) : ℝ) ^ k / ((d : ℕ) : ℝ) ^ ℓ := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have : (0 : ℕ) < d := by omega
    exact_mod_cast this
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd0
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have h1 : 1 ≤ d := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hp : moveProb d = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
    unfold moveProb; rw [hcast]; field_simp
  unfold Binomial.binomPMF
  rw [hp, show (1 : ℝ) - ((d - 1 : ℕ) : ℝ) / (d : ℝ) = 1 / (d : ℝ) by rw [hcast]; field_simp; ring]
  simp only [div_pow, one_pow]
  rw [show (d : ℝ) ^ ℓ = (d : ℝ) ^ k * (d : ℝ) ^ (ℓ - k) by
        rw [← pow_add]; congr 1; omega]
  field_simp

omit [Fintype S] in
/-- **The ball restriction is vacuous on the conditional walk for `k ≤ ballRadius t`.** The
conditional endpoint is the endpoint of a dart walk of length `k` (`condWalkEnd_eq_walkEnd`), so
by walk reversal (`m_mem_ballFinset_walkEnd`) it seats `m`, and the seated and unrestricted
conditional probabilities agree. -/
theorem readProbCondSeatedOcc_eq_readProbCondOcc [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V) (a : S)
    (hk : k ≤ ballRadius t) :
    readProbCondSeatedOcc G hreg hloops t sigmaTilde k m a =
      readProbCondOcc G hreg hloops t sigmaTilde k m a := by
  unfold readProbCondSeatedOcc readProbCondOcc
  have hcount : readCountCondSeatedOcc G hreg hloops t sigmaTilde k m a =
      readCountCondOcc G hreg hloops t sigmaTilde k m a := by
    unfold readCountCondSeatedOcc readCountCondOcc
    refine congrArg Finset.card (Finset.filter_congr fun ch _ => ?_)
    have hmem : m ∈ ballFinset G hreg t (condWalkEnd G hreg hloops k m ch) := by
      obtain ⟨c', hc'⟩ := condWalkEnd_eq_walkEnd G hreg hloops k m ch
      rw [hc']
      exact m_mem_ballFinset_walkEnd G hreg t k m c' hk
    simp only [hmem, and_true]
  rw [hcount]

/-! ## Equation (10): the loop mixture -/

omit [Fintype V] [Fintype S] in
/-- **Equation (10), the loop mixture.** A length-`ℓ` uniform dart walk splits, via its
marked-loop pattern, into a `Binomial(ℓ, p)` number `k` of moves (`p = moveProb d = (d−1)/d`)
and the `(d−1)`-ary conditional walk on those moves:

  `readProbOcc ℓ m a = ∑_{k ≤ ℓ} binomPMF ℓ p k · readProbCondOcc k m a`.

In the lazy model the corresponding `selfLoopReadProb` is a mixture by definition. Here the
identity comes from the correspondence between sequences `Fin ℓ → Fin d` and pairs (stay
pattern, conditional move choices), with per-pattern weight `(1/d)^{stays}·((d−1)/d)^{moves}`
summing to `binomPMF ℓ p k`. -/
theorem readProbOcc_eq_condMixture [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (ℓ : ℕ) (m : V) (a : S) :
    readProbOcc G hreg t sigmaTilde ℓ m a =
      ∑ k ∈ Finset.range (ℓ + 1),
        Binomial.binomPMF ℓ (moveProb d) k *
          readProbCondOcc G hreg hloops t sigmaTilde k m a := by
  classical
  have : Nonempty V := ⟨m⟩
  have hd2 : 2 ≤ d := two_le_d_of_loop G hreg hloops
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have : (0 : ℕ) < d := by omega
    exact_mod_cast this
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : (0 : ℕ) < d - 1 := by omega
    exact_mod_cast this
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd0
  have hd1ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd1
  -- Rewrite `readCountOcc` as the generic count with `Q = True` and apply the counting identity.
  have hRC : readCountOcc G hreg t sigmaTilde ℓ m a =
      genReadCountP G hreg t sigmaTilde (fun _ => True) m m ℓ a := by
    unfold readCountOcc genReadCountP
    exact congrArg Finset.card (Finset.filter_congr fun c _ => by simp)
  unfold readProbOcc
  rw [hRC, genReadCountP_eq_sum_choose G hreg hloops t sigmaTilde (fun _ => True) m a ℓ m]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hcc : readCountCondOcc G hreg hloops t sigmaTilde k m a =
      genCondReadCountP G hreg hloops t sigmaTilde (fun _ => True) m m k a := by
    unfold readCountCondOcc genCondReadCountP
    exact congrArg Finset.card (Finset.filter_congr fun ch _ => by simp)
  unfold readProbCondOcc
  rw [hcc, binomPMF_moveProb_eq hd2 hk]
  field_simp

omit [Fintype V] [Fintype S] in
/-- **Seated loop mixture.** The seated analogue of `readProbOcc_eq_condMixture`: the seated
reading probability is the binomial mixture of the seated conditional reading probabilities. -/
theorem readProbSeatedOcc_eq_condSeatedMixture [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (ℓ : ℕ) (m : V) (a : S) :
    readProbSeatedOcc G hreg t sigmaTilde ℓ m a =
      ∑ k ∈ Finset.range (ℓ + 1),
        Binomial.binomPMF ℓ (moveProb d) k *
          readProbCondSeatedOcc G hreg hloops t sigmaTilde k m a := by
  classical
  have : Nonempty V := ⟨m⟩
  have hd2 : 2 ≤ d := two_le_d_of_loop G hreg hloops
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have : (0 : ℕ) < d := by omega
    exact_mod_cast this
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : (0 : ℕ) < d - 1 := by omega
    exact_mod_cast this
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd0
  have hd1ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd1
  have hRC : readCountSeatedOcc G hreg t sigmaTilde ℓ m a =
      genReadCountP G hreg t sigmaTilde (fun w => m ∈ ballFinset G hreg t w) m m ℓ a := by
    unfold readCountSeatedOcc genReadCountP
    exact congrArg Finset.card (Finset.filter_congr fun c _ => Iff.rfl)
  unfold readProbSeatedOcc
  rw [hRC,
    genReadCountP_eq_sum_choose G hreg hloops t sigmaTilde
      (fun w => m ∈ ballFinset G hreg t w) m a ℓ m]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hcc : readCountCondSeatedOcc G hreg hloops t sigmaTilde k m a =
      genCondReadCountP G hreg hloops t sigmaTilde
        (fun w => m ∈ ballFinset G hreg t w) m m k a := by
    unfold readCountCondSeatedOcc genCondReadCountP
    exact congrArg Finset.card (Finset.filter_congr fun ch _ => Iff.rfl)
  unfold readProbCondSeatedOcc
  rw [hcc, binomPMF_moveProb_eq hd2 hk]
  field_simp

/-! ## Window restrictions of the mixture (analogues of the lazy `selfLoopReadProb_*` lemmas) -/

omit [Fintype V] [Fintype S] in
/-- **Extending the mixture window by zero terms.**  Since `binomPMF ℓ p k = 0` for
`k > ℓ`, the length-`ℓ` mixture over `range (ℓ+1)` equals the same mixture over any
larger window `range (M+1)`. -/
theorem readProbOcc_eq_condMixture_range [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) {ℓ M : ℕ} (hℓM : ℓ ≤ M)
    (m : V) (a : S) :
    readProbOcc G hreg t sigmaTilde ℓ m a =
      ∑ k ∈ Finset.range (M + 1),
        Binomial.binomPMF ℓ (moveProb d) k *
          readProbCondOcc G hreg hloops t sigmaTilde k m a := by
  rw [readProbOcc_eq_condMixture G hreg hloops t sigmaTilde ℓ m a]
  refine Finset.sum_subset (Finset.range_mono (by omega : ℓ + 1 ≤ M + 1)) ?_
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  rw [Binomial.binomPMF_zero_of_lt (by omega : ℓ < k), zero_mul]

omit [Fintype V] [Fintype S] in
/-- **Restricted-window lower bound.** Dropping the (nonnegative) terms outside the
concentration window `|k − p n| ≤ c √n`, the length-`n` mixture restricted to that window is at
most `readProbOcc n`. -/
theorem readProbOcc_restricted_ge [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd : 0 < d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (c : ℝ) (n m₂ : ℕ)
    (hnm : n ≤ m₂) (m : V) (a : S) :
    (∑ k ∈ (Finset.range (m₂ + 1)).filter
        (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n),
        Binomial.binomPMF n (moveProb d) k *
          readProbCondOcc G hreg hloops t sigmaTilde k m a)
      ≤ readProbOcc G hreg t sigmaTilde n m a := by
  rw [readProbOcc_eq_condMixture_range G hreg hloops t sigmaTilde hnm m a]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro k _ _
  exact mul_nonneg
    (Binomial.binomPMF_nonneg (moveProb_nonneg (by omega)) (moveProb_le_one hd) k)
    (readProbCondOcc_nonneg G hreg hloops t sigmaTilde k m a)

omit [Fintype V] [Fintype S] in
/-- **Restricted-window upper bound with Chebyshev tail.** The length-`m₂` mixture splits into
its part on the concentration window and the remaining tail; since `readProbCondOcc ≤ 1`, the
tail is at most the binomial tail mass. -/
theorem readProbOcc_le_restricted_add_tail [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (c : ℝ) (n m₂ : ℕ)
    (m : V) (a : S) :
    readProbOcc G hreg t sigmaTilde m₂ m a ≤
      (∑ k ∈ (Finset.range (m₂ + 1)).filter
          (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF m₂ (moveProb d) k *
            readProbCondOcc G hreg hloops t sigmaTilde k m a)
      + (∑ k ∈ (Finset.range (m₂ + 1)).filter
          (fun k : ℕ => c * Real.sqrt n < |(k : ℝ) - moveProb d * (n : ℝ)|),
          Binomial.binomPMF m₂ (moveProb d) k) := by
  rw [readProbOcc_eq_condMixture_range G hreg hloops t sigmaTilde (le_refl m₂) m a]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m₂ + 1))
    (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n)
    (fun k => Binomial.binomPMF m₂ (moveProb d) k *
      readProbCondOcc G hreg hloops t sigmaTilde k m a)]
  gcongr
  have hfilter_eq : (Finset.range (m₂ + 1)).filter
        (fun k : ℕ => ¬ (|(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n))
      = (Finset.range (m₂ + 1)).filter
        (fun k : ℕ => c * Real.sqrt n < |(k : ℝ) - moveProb d * (n : ℝ)|) := by
    apply Finset.filter_congr; intro k _; simp only [not_le]
  rw [hfilter_eq]
  refine Finset.sum_le_sum fun k _ => ?_
  calc Binomial.binomPMF m₂ (moveProb d) k *
          readProbCondOcc G hreg hloops t sigmaTilde k m a
      ≤ Binomial.binomPMF m₂ (moveProb d) k * 1 :=
        mul_le_mul_of_nonneg_left
          (readProbCondOcc_le_one G hreg hloops hd2 t sigmaTilde k m a)
          (Binomial.binomPMF_nonneg (moveProb_nonneg (by omega)) (moveProb_le_one (by omega)) k)
    _ = Binomial.binomPMF m₂ (moveProb d) k := mul_one _

/-! ## Reading probabilities at nearby lengths (analogue of `selfLoopBridge_general_of_pt`) -/

omit [Fintype V] [Fintype S] in
/-- **Comparison at nearby lengths, given Lemma 6.4's pointwise ratio `hpt`.** For a reference
length `n` with `n₀ < n − √n` and any length `R` with `n − √n ≤ R < n + √n` (on either side of
`n`),

  `τ · (readProbOcc R m a − 2p(1−p)/(c−p)²) ≤ readProbOcc n m a`   (`p = moveProb d`).

Analogue of `selfLoopBridge_general_of_pt`; uses the re-centred Chebyshev tail
`PoweringData.binomPMF_recenter_tail_le`. -/
theorem readProbOcc_general_bridge_of_pt [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) {c : ℝ} (hc : moveProb d < c)
    {τ : ℝ} (hτ0 : 0 < τ) (n₀ : ℝ)
    (hpt : ∀ (n m : ℕ), n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m : ℝ) → (m : ℝ) < (n : ℝ) + Real.sqrt n →
        ∀ k : ℕ, |(k : ℝ) - moveProb d * n| ≤ c * Real.sqrt n → k ≤ m →
          τ * Binomial.binomPMF m (moveProb d) k ≤ Binomial.binomPMF n (moveProb d) k)
    (n R : ℕ) (hn : 1 ≤ n) (hn0 : n₀ < (n : ℝ) - Real.sqrt n)
    (hlo : (n : ℝ) - Real.sqrt n ≤ (R : ℝ)) (hhi : (R : ℝ) < (n : ℝ) + Real.sqrt n)
    (m : V) (a : S) :
    τ * (readProbOcc G hreg t sigmaTilde R m a
          - 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2)
      ≤ readProbOcc G hreg t sigmaTilde n m a := by
  have hp0 : 0 < moveProb d := moveProb_pos hd2
  have hp1 : moveProb d < 1 := moveProb_lt_one (by omega)
  have hd : 0 < d := by omega
  set M := max n R with hMdef
  have hnM : n ≤ M := le_max_left _ _
  have hRM : R ≤ M := le_max_right _ _
  have hge := readProbOcc_restricted_ge G hreg hloops hd t sigmaTilde c n M hnM m a
  have hwm : τ * (∑ k ∈ (Finset.range (M + 1)).filter
        (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n),
        Binomial.binomPMF R (moveProb d) k *
          readProbCondOcc G hreg hloops t sigmaTilde k m a)
      ≤ ∑ k ∈ (Finset.range (M + 1)).filter
          (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF n (moveProb d) k *
            readProbCondOcc G hreg hloops t sigmaTilde k m a := by
    refine Binomial.windowed_mixture_ratio _
      (fun k => Binomial.binomPMF n (moveProb d) k) (fun k => Binomial.binomPMF R (moveProb d) k)
      (fun k => readProbCondOcc G hreg hloops t sigmaTilde k m a)
      (fun k _ => readProbCondOcc_nonneg G hreg hloops t sigmaTilde k m a) ?_
    intro k hk
    rw [Finset.mem_filter] at hk
    rcases le_or_gt k R with hkR | hkR
    · exact hpt n R hn0 hlo hhi k hk.2 hkR
    · rw [Binomial.binomPMF_zero_of_lt hkR, mul_zero]
      exact Binomial.binomPMF_nonneg hp0.le hp1.le k
  have hRsum : (∑ k ∈ (Finset.range (R + 1)).filter
        (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n),
        Binomial.binomPMF R (moveProb d) k *
          readProbCondOcc G hreg hloops t sigmaTilde k m a)
      = ∑ k ∈ (Finset.range (M + 1)).filter
          (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF R (moveProb d) k *
            readProbCondOcc G hreg hloops t sigmaTilde k m a := by
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hx.2⟩
    · intro k hkM hkR
      rw [Finset.mem_filter, Finset.mem_range] at hkM
      have hkr1 : ¬ (k < R + 1) := fun hmem =>
        hkR (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmem, hkM.2⟩)
      rw [Binomial.binomPMF_zero_of_lt (by omega : R < k), zero_mul]
  have hadd := readProbOcc_le_restricted_add_tail G hreg hloops hd2 t sigmaTilde c n R m a
  have htail := PoweringData.binomPMF_recenter_tail_le (p := moveProb d) (c := c)
    hp0.le hp1.le hc hn hlo hhi (R := R)
  have hA_ge : readProbOcc G hreg t sigmaTilde R m a
        - 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2
      ≤ ∑ k ∈ (Finset.range (R + 1)).filter
          (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF R (moveProb d) k *
            readProbCondOcc G hreg hloops t sigmaTilde k m a := by
    linarith [hadd, htail]
  have h1 : τ * (readProbOcc G hreg t sigmaTilde R m a
        - 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2)
      ≤ τ * (∑ k ∈ (Finset.range (R + 1)).filter
          (fun k : ℕ => |(k : ℝ) - moveProb d * (n : ℝ)| ≤ c * Real.sqrt n),
          Binomial.binomPMF R (moveProb d) k *
            readProbCondOcc G hreg hloops t sigmaTilde k m a) :=
    mul_le_mul_of_nonneg_left hA_ge hτ0.le
  rw [hRsum] at h1
  linarith [h1, hwm, hge]

/-! ## Equation (9) at the popular opinion -/

omit [Fintype V] in
/-- **Equation (9) at the popular opinion.** For `1 ≤ n` and under the constant-choice
hypothesis `hS`, there are `τ ∈ (0,1)` and `n₀` such that if
`n₀ < n − √n ≤ ballRadius t < n + √n` then for every `m`

  `τ/(2|S|) ≤ readProbOcc n m (popularOpinion … m)`.

Proved from `readProbOcc_general_bridge_of_pt` with `R := ballRadius t` and the bound
`inv_card_le_readProbOcc_popular` (`1/|S| ≤ readProbOcc (ballRadius t) …`), with `hS` absorbing
the tail. As stated, `n₀` is chosen after `n`, so any `n₀ ≥ n − √n` satisfies the conclusion
vacuously; the proof's `n₀` comes from `Binomial.lemma_6_4_pointwise` and does not depend on
`n`. -/
theorem readProbOcc_anchor_bridge [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) {c : ℝ} (hc : moveProb d < c)
    (hS : 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ)))
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
        n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (ballRadius t : ℝ) →
        (ballRadius t : ℝ) < (n : ℝ) + Real.sqrt n →
          ∀ m : V, τ / (2 * (Fintype.card S : ℝ)) ≤
            readProbOcc G hreg t sigmaTilde n m (popularOpinion G hreg t sigmaTilde m) := by
  have hp0 : 0 < moveProb d := moveProb_pos hd2
  have hp1 : moveProb d < 1 := moveProb_lt_one (by omega)
  have hd : 0 < d := by omega
  have hc0 : (0 : ℝ) < c := lt_trans hp0 hc
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc0
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro hn0 hlo hhi m
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hbridge := readProbOcc_general_bridge_of_pt G hreg hloops hd2 t sigmaTilde hc hτ0 n₀ hpt
    n (ballRadius t) hn hn0 hlo hhi m (popularOpinion G hreg t sigmaTilde m)
  have hanchor : 1 / (Fintype.card S : ℝ) ≤
      readProbOcc G hreg t sigmaTilde (ballRadius t) m (popularOpinion G hreg t sigmaTilde m) :=
    inv_card_le_readProbOcc_popular G hreg t sigmaTilde hd m
  have heq : 1 / (Fintype.card S : ℝ) - 1 / (2 * (Fintype.card S : ℝ))
      = 1 / (2 * (Fintype.card S : ℝ)) := by field_simp; ring
  have hAtb : 1 / (2 * (Fintype.card S : ℝ)) ≤
      readProbOcc G hreg t sigmaTilde (ballRadius t) m (popularOpinion G hreg t sigmaTilde m)
        - 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2 := by
    linarith [hanchor, hS, heq]
  calc τ / (2 * (Fintype.card S : ℝ))
      = τ * (1 / (2 * (Fintype.card S : ℝ))) := by rw [mul_one_div]
    _ ≤ τ * (readProbOcc G hreg t sigmaTilde (ballRadius t) m
          (popularOpinion G hreg t sigmaTilde m)
          - 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2) :=
        mul_le_mul_of_nonneg_left hAtb hτ0.le
    _ ≤ _ := hbridge

/-! ## The seated reading probability (Chebyshev tail on the number of moves) -/

omit [Fintype S] in
/-- **Seated versus unrestricted reading probability.** The two differ only on move counts
`k > ballRadius t`, which are rare when `p·ℓ < ballRadius t` (`p = moveProb d`). For `2 ≤ d` and
`p·ℓ < ballRadius t`,

  `readProbOcc ℓ m a − ℓ·p·(1−p)/((ballRadius t) − p·ℓ)² ≤ readProbSeatedOcc ℓ m a`.

Analogue of `selfLoopReadProbSeated_ge_sub_moveTail`. By the two mixture identities, on
`k ≤ ballRadius t` the seated and unrestricted weights agree
(`readProbCondSeatedOcc_eq_readProbCondOcc`); the remaining unrestricted part is at most the
Chebyshev tail on the number of moves (`binomPMF_tail_le`), since `readProbCondOcc ≤ 1`. -/
theorem readProbSeatedOcc_ge_sub_moveTail [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (ℓ : ℕ) (m : V) (a : S)
    (hrad : moveProb d * (ℓ : ℝ) < (ballRadius t : ℝ)) :
    readProbOcc G hreg t sigmaTilde ℓ m a
        - (ℓ : ℝ) * moveProb d * (1 - moveProb d)
            / ((ballRadius t : ℝ) - moveProb d * (ℓ : ℝ)) ^ 2
      ≤ readProbSeatedOcc G hreg t sigmaTilde ℓ m a := by
  classical
  have hp0 : 0 < moveProb d := moveProb_pos hd2
  have hp1 : moveProb d < 1 := moveProb_lt_one (by omega)
  set p := moveProb d with hpdef
  set D : ℝ := (ballRadius t : ℝ) - p * (ℓ : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; linarith
  -- The seated probability is at least its part on `k ≤ ballRadius t`.
  have hseat_ge :
      (∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => k ≤ ballRadius t),
          Binomial.binomPMF ℓ p k * readProbCondSeatedOcc G hreg hloops t sigmaTilde k m a)
        ≤ readProbSeatedOcc G hreg t sigmaTilde ℓ m a := by
    rw [readProbSeatedOcc_eq_condSeatedMixture G hreg hloops t sigmaTilde ℓ m a]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro k _ _
    exact mul_nonneg (Binomial.binomPMF_nonneg hp0.le hp1.le k)
      (readProbCondSeatedOcc_nonneg G hreg hloops t sigmaTilde k m a)
  -- On `k ≤ ballRadius t` the seated and unrestricted weights agree.
  have hlow_eq :
      (∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => k ≤ ballRadius t),
          Binomial.binomPMF ℓ p k * readProbCondSeatedOcc G hreg hloops t sigmaTilde k m a)
        = ∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => k ≤ ballRadius t),
          Binomial.binomPMF ℓ p k * readProbCondOcc G hreg hloops t sigmaTilde k m a := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [readProbCondSeatedOcc_eq_readProbCondOcc G hreg hloops t sigmaTilde k m a hk.2]
  -- Split the unrestricted probability into its parts on `k ≤ ballRadius t` and on the rest.
  have hsplit :
      readProbOcc G hreg t sigmaTilde ℓ m a
        = (∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => k ≤ ballRadius t),
            Binomial.binomPMF ℓ p k * readProbCondOcc G hreg hloops t sigmaTilde k m a)
          + ∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => ¬ (k ≤ ballRadius t)),
            Binomial.binomPMF ℓ p k * readProbCondOcc G hreg hloops t sigmaTilde k m a := by
    rw [readProbOcc_eq_condMixture G hreg hloops t sigmaTilde ℓ m a, hpdef]
    rw [Finset.sum_filter_add_sum_filter_not]
  -- The part on `k > ballRadius t` is at most the Chebyshev tail on the number of moves.
  have hhigh_le :
      (∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => ¬ (k ≤ ballRadius t)),
          Binomial.binomPMF ℓ p k * readProbCondOcc G hreg hloops t sigmaTilde k m a)
        ≤ (ℓ : ℝ) * p * (1 - p) / D ^ 2 := by
    have hstep1 :
        (∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => ¬ (k ≤ ballRadius t)),
            Binomial.binomPMF ℓ p k * readProbCondOcc G hreg hloops t sigmaTilde k m a)
          ≤ ∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => ¬ (k ≤ ballRadius t)),
            Binomial.binomPMF ℓ p k := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc Binomial.binomPMF ℓ p k * readProbCondOcc G hreg hloops t sigmaTilde k m a
          ≤ Binomial.binomPMF ℓ p k * 1 :=
            mul_le_mul_of_nonneg_left
              (readProbCondOcc_le_one G hreg hloops hd2 t sigmaTilde k m a)
              (Binomial.binomPMF_nonneg hp0.le hp1.le k)
        _ = Binomial.binomPMF ℓ p k := mul_one _
    have hsub :
        (Finset.range (ℓ + 1)).filter (fun k => ¬ (k ≤ ballRadius t))
          ⊆ (Finset.range (ℓ + 1)).filter (fun k : ℕ => D < |(k : ℝ) - p * (ℓ : ℝ)|) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have hkb : ballRadius t < k := Nat.lt_of_not_le hk.2
      have hkR : (ballRadius t : ℝ) < (k : ℝ) := by exact_mod_cast hkb
      rw [hDdef, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - p * (ℓ : ℝ))]
      linarith
    have hstep2 :
        (∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => ¬ (k ≤ ballRadius t)),
            Binomial.binomPMF ℓ p k)
          ≤ ∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k : ℕ => D < |(k : ℝ) - p * (ℓ : ℝ)|),
            Binomial.binomPMF ℓ p k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => Binomial.binomPMF_nonneg hp0.le hp1.le k)
    have hcheb := Binomial.binomPMF_tail_le (n := ℓ) hp0.le hp1.le hD
    linarith [hstep1, hstep2, hcheb]
  have hcomb : readProbOcc G hreg t sigmaTilde ℓ m a - (ℓ : ℝ) * p * (1 - p) / D ^ 2
      ≤ ∑ k ∈ (Finset.range (ℓ + 1)).filter (fun k => k ≤ ballRadius t),
          Binomial.binomPMF ℓ p k * readProbCondOcc G hreg hloops t sigmaTilde k m a := by
    rw [hsplit]; linarith [hhigh_le]
  rw [hlow_eq] at hseat_ge
  rw [hDdef] at hcomb
  linarith [hcomb, hseat_ge]

/-! ## Seated bounds for all middle indices with one constant `τ` -/

/-- **Seated lower bound at the popular opinion for one length.** Given Lemma 6.4's pointwise
ratio `hpt`, the constant-choice condition `hS`, and the window and move-tail conditions for the
length `n`, the seated reading probability of the popular opinion is at least `τ/(4|S|)`.
Analogue of `lazy_seat_readProb_ge_of_pt`. -/
theorem native_seat_readProb_ge_of_pt [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) {c : ℝ} (hc : moveProb d < c)
    {τ : ℝ} (hτ0 : 0 < τ) (n₀ : ℝ)
    (hpt : ∀ (n m : ℕ), n₀ < (n : ℝ) - Real.sqrt n →
        (n : ℝ) - Real.sqrt n ≤ (m : ℝ) → (m : ℝ) < (n : ℝ) + Real.sqrt n →
        ∀ k : ℕ, |(k : ℝ) - moveProb d * n| ≤ c * Real.sqrt n → k ≤ m →
          τ * Binomial.binomPMF m (moveProb d) k ≤ Binomial.binomPMF n (moveProb d) k)
    (hS : 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ)))
    (n : ℕ) (hn : 1 ≤ n)
    (hn0 : n₀ < (n : ℝ) - Real.sqrt n)
    (hlo : (n : ℝ) - Real.sqrt n ≤ (ballRadius t : ℝ))
    (hhi : (ballRadius t : ℝ) < (n : ℝ) + Real.sqrt n)
    (hmove : (n : ℝ) * moveProb d * (1 - moveProb d)
        / ((ballRadius t : ℝ) - moveProb d * (n : ℝ)) ^ 2 ≤ τ / (4 * (Fintype.card S : ℝ)))
    (hrad : moveProb d * (n : ℝ) < (ballRadius t : ℝ)) (m : V) :
    τ / (4 * (Fintype.card S : ℝ)) ≤
      readProbSeatedOcc G hreg t sigmaTilde n m (popularOpinion G hreg t sigmaTilde m) := by
  have hd : 0 < d := by omega
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  have hbridge := readProbOcc_general_bridge_of_pt G hreg hloops hd2 t sigmaTilde hc hτ0 n₀ hpt
    n (ballRadius t) hn hn0 hlo hhi m (popularOpinion G hreg t sigmaTilde m)
  have hanchor : 1 / (Fintype.card S : ℝ) ≤
      readProbOcc G hreg t sigmaTilde (ballRadius t) m (popularOpinion G hreg t sigmaTilde m) :=
    inv_card_le_readProbOcc_popular G hreg t sigmaTilde hd m
  have heq : 1 / (Fintype.card S : ℝ) - 1 / (2 * (Fintype.card S : ℝ))
      = 1 / (2 * (Fintype.card S : ℝ)) := by field_simp; ring
  have hAtb : 1 / (2 * (Fintype.card S : ℝ)) ≤
      readProbOcc G hreg t sigmaTilde (ballRadius t) m (popularOpinion G hreg t sigmaTilde m)
        - 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2 := by
    linarith [hanchor, hS, heq]
  have hballfree : τ / (2 * (Fintype.card S : ℝ)) ≤
      readProbOcc G hreg t sigmaTilde n m (popularOpinion G hreg t sigmaTilde m) := by
    calc τ / (2 * (Fintype.card S : ℝ))
        = τ * (1 / (2 * (Fintype.card S : ℝ))) := by rw [mul_one_div]
      _ ≤ τ * (readProbOcc G hreg t sigmaTilde (ballRadius t) m
            (popularOpinion G hreg t sigmaTilde m)
            - 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2) :=
          mul_le_mul_of_nonneg_left hAtb hτ0.le
      _ ≤ _ := hbridge
  have hpartA := readProbSeatedOcc_ge_sub_moveTail G hreg hloops hd2 t sigmaTilde n m
    (popularOpinion G hreg t sigmaTilde m) hrad
  have hsplit : τ / (2 * (Fintype.card S : ℝ)) - τ / (4 * (Fintype.card S : ℝ))
      = τ / (4 * (Fintype.card S : ℝ)) := by field_simp; ring
  linarith [hpartA, hballfree, hmove, hsplit]

/-- **Seated bounds for every middle index with one `τ`.** There are `τ ∈ (0,1)` and `n₀` such
that for every index `i` satisfying the size, move and radius conditions for the prefix length
`i−1` and the suffix length `t−i`, both seated count bounds hold:

  `(τ/(4|S|))·d^{i−1} ≤ readCountSeatedOcc (i−1) m (popularOpinion … m)`   and
  `(τ/(4|S|))·d^{t−i} ≤ readCountSeatedOcc (t−i) m' (popularOpinion … m')`.

Analogue of `lazy_expectNiOn_ge_v3_uniform`, with `τ, n₀` chosen before `i`. The decomposition
into edge counts and the first moment are in `PCP.Dinur.Powering.FirstMoment`. As stated, `n₀`
is chosen after `t`, and any `n₀ ≥ ballRadius t` makes the hypotheses unsatisfiable; the proof's
`n₀` comes from `Binomial.lemma_6_4_pointwise` and does not depend on `t`. -/
theorem eq9_anchor_uniform [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) {c : ℝ} (hc : moveProb d < c)
    (hS : 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ))) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ,
      ∀ i : ℕ, 1 ≤ i - 1 →
        n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) →
        ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ) →
        (ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ) →
        ((i - 1 : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
            / ((ballRadius t : ℝ) - moveProb d * ((i - 1 : ℕ) : ℝ)) ^ 2
          ≤ τ / (4 * (Fintype.card S : ℝ)) →
        moveProb d * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ) →
        1 ≤ t - i →
        n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) →
        ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ) →
        (ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ) →
        ((t - i : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
            / ((ballRadius t : ℝ) - moveProb d * ((t - i : ℕ) : ℝ)) ^ 2
          ≤ τ / (4 * (Fintype.card S : ℝ)) →
        moveProb d * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ) →
          (∀ m : V, (τ / (4 * (Fintype.card S : ℝ))) * (d : ℝ) ^ (i - 1) ≤
              (readCountSeatedOcc G hreg t sigmaTilde (i - 1) m
                (popularOpinion G hreg t sigmaTilde m) : ℝ)) ∧
          (∀ m' : V, (τ / (4 * (Fintype.card S : ℝ))) * (d : ℝ) ^ (t - i) ≤
              (readCountSeatedOcc G hreg t sigmaTilde (t - i) m'
                (popularOpinion G hreg t sigmaTilde m') : ℝ)) := by
  have hp0 : 0 < moveProb d := moveProb_pos hd2
  have hp1 : moveProb d < 1 := moveProb_lt_one (by omega)
  have hd : 0 < d := by omega
  have hc0 : (0 : ℝ) < c := lt_trans hp0 hc
  obtain ⟨τ, hτ0, hτ1, n₀, hpt⟩ := Binomial.lemma_6_4_pointwise hp0 hp1 hc0
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro i hiP1 hn0P hwP1 hwP2 hmoveP hradP hiS1 hn0S hwS1 hwS2 hmoveS hradS
  have hdpowP : (0 : ℝ) < (d : ℝ) ^ (i - 1) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  have hdpowS : (0 : ℝ) < (d : ℝ) ^ (t - i) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  refine ⟨fun m => ?_, fun m' => ?_⟩
  · have hpr := native_seat_readProb_ge_of_pt G hreg hloops hd2 t sigmaTilde hc hτ0 n₀ hpt hS
      (i - 1) hiP1 hn0P hwP1 hwP2 hmoveP hradP m
    unfold readProbSeatedOcc at hpr
    rw [le_div_iff₀ hdpowP] at hpr
    exact hpr
  · have hsu := native_seat_readProb_ge_of_pt G hreg hloops hd2 t sigmaTilde hc hτ0 n₀ hpt hS
      (t - i) hiS1 hn0S hwS1 hwS2 hmoveS hradS m'
    unfold readProbSeatedOcc at hsu
    rw [le_div_iff₀ hdpowS] at hsu
    exact hsu

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
