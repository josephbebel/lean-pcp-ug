import PCP.Dinur.Powering.Eq9
import PCP.Dinur.Powering.HitPredicates
import PCP.Dinur.Powering.SecondMomentDefs
import PCP.Dinur.Amplification.Numerics

/-!
# First moment of the hit count for the occurrence-powered graph (Dinur, equation (8))

The first-moment bound `E[N] ≳ √t · UNSAT` in the proof of the amplification lemma of I. Dinur,
*The PCP theorem by gap amplification* (§6), for the multiset (occurrence) power of a constraint
graph. Here `N` counts the middle-window steps of a random length-`t` walk that traverse an edge
rejected under the decoded assignment. The file builds on the hit predicates of
`PCP.Dinur.Powering.HitPredicates` (`NiOn`, `NcountOn`, `Ncount_eq_on`), the seated reading
counts of `PCP.Dinur.Powering.ReadProb` (`readCountSeatedOcc`), the bounds at the popular opinion
of `PCP.Dinur.Powering.Eq9` (`eq9_anchor_uniform`), and the window arithmetic of
`PCP.Dinur.Amplification.Numerics` and `PCP.Dinur.Amplification.WindowRegime` (`hwin_of_card`,
`middleWindow_card_ge`).

## Main results

1. **Equation (8), lower-bound form** (`expectNiOcc_ge_of_marginals`). The per-index first
   moment `expectNiOcc σ i := (1/|walkSpace|)·∑_x NiOn σ x i` is at least
   `c0²·(G.unsatFracOn σ)` once the seated prefix and suffix marginals at every vertex are at
   least `c0·d^{i−1}` and `c0·d^{t−i}`.

2. **Per-index bound at the popular opinion** (`expectNiOcc_anchor_ge_uniform`). Combining (1)
   with `eq9_anchor_uniform`: one constant `τ` from Lemma 6.4 gives
   `((τ/(4|S|))²)·unsatFracOn(anchor) ≤ expectNiOcc(anchor) i` for every middle-window index
   satisfying the side conditions of `eq9_anchor_uniform`.

3. **The first moment** (`expectNcountOcc_anchor_ge`, `expectNcountOcc_popularOpinion_eq`). By
   linearity `expectNcountOcc σ = ∑_{i∈mw} expectNiOcc σ i`, and `hwin_of_card` turns (2) into
   `c1·√t·ρ ≤ expectNcountOcc(anchor)` with `c1 := ((τ/(4|S|))²)/2`.
   `expectNcountOcc_popularOpinion_eq` rewrites the left side into the
   `∑_x (1/|walkSpace|)·Ncount x` form of the hypothesis `hEN` of
   `UNSAT_power_ge_amplified_of_moments` (via `Ncount_eq_on`).

## Orientation of the prefix in equation (8)

The sum `∑_{x=(u,c)} NiOn σ x i` is reindexed by splitting the choice function
`c : Fin t → Fin d` into a length-`(i−1)` prefix (walk `u → m_src`), the step-`i` dart choice
(dart `a` from `m_src`, edge `e`, target `m_tgt`), and a length-`(t−i)` suffix
(walk `m_tgt → endv`). Grouping by the middle dart `a`, the **suffix** factor is directly
`readCountSeatedOcc (t−i) m_tgt (σ m_tgt)` (the reader is the walk endpoint `endv`, reading the
suffix start `m_tgt`). The **prefix** factor equals `readCountSeatedOcc (i−1) m_src (σ m_src)`
only after reversing the walk: in the hit predicate the prefix reader is the walk start `u`,
reading the prefix end `m_src`, the reverse of the orientation in `readCountSeatedOcc`. The two
agree by the counting identity
`∑_u [reads]·walkCount (i−1) u m_src = ∑_u [reads]·walkCount (i−1) m_src u`, which is
`walkCount_symm` applied termwise. Both orientations `(r,true)` and `(r,false)` of each rejecting
edge occurrence contribute a full `prefix·suffix` product, so the rejecting darts have weight
`2·unsatCount`, and the normalisations `d^{i−1}·d^{t−i} = d^{t−1}` and `d·|V| = 2·numEdges`
(handshake) reduce the constant to `c0²·unsatCount/numEdges = c0²·unsatFracOn σ`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph
namespace MultisetPowering

open scoped BigOperators

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-! ## Per-index and total first moments -/

/-- **Per-index first moment** `E[Nᵢ]`: the average over the walk sample space of the step-`i`
hit indicator `NiOn` for the assignment `σ`. -/
noncomputable def expectNiOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S) (i : ℕ) : ℝ :=
  (1 / ((walkSpace G hreg t).card : ℝ)) *
    ∑ x ∈ walkSpace G hreg t, (NiOn G hreg t sigmaTilde σ x i : ℝ)

/-- **Total first moment** `E[N]`: the average over the walk sample space of the middle-window
hit count `NcountOn` for the assignment `σ`. -/
noncomputable def expectNcountOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S) : ℝ :=
  (1 / ((walkSpace G hreg t).card : ℝ)) *
    ∑ x ∈ walkSpace G hreg t, (NcountOn G hreg t sigmaTilde σ x : ℝ)

omit [Fintype S] in
/-- **Linearity of expectation over the middle window.**  Since `NcountOn` is the
middle-window sum of the per-index indicators `NiOn`, the total first moment is the
window sum of the per-index first moments. -/
theorem expectNcountOcc_eq_sum_expectNiOcc [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (σ : Assignment V S) :
    expectNcountOcc G hreg t sigmaTilde σ =
      ∑ i ∈ PoweringData.middleWindow t, expectNiOcc G hreg t sigmaTilde σ i := by
  classical
  unfold expectNcountOcc expectNiOcc
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [NcountOn, Nat.cast_sum]

/-! ## Equation (8), lower-bound form -/

omit [Fintype V] [Fintype S] [DecidableEq S] in
/-- The walk `x` is hit at step `i` (`hitByEdgeOn`) if the step-`i` dart's edge rejects `σ`, the
walk start seats the dart source and reads it as `σ` does, and the walk endpoint seats the dart
target and reads it as `σ` does. The hypotheses do not depend on the dart's orientation. -/
theorem hitByEdgeOn_of_stepDart_src_tgt [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (σ : Assignment V S)
    (x : WalkIndex V d t) (i : ℕ) (hpos : 0 < i) (hle : i ≤ t)
    (hrej : ¬ SatisfiesEdge σ (dartEdge G (walkStepDart G hreg x i hpos hle)))
    (hsrcOp : opinionAt G hreg t sigmaTilde x.1
        (dartSrc G (walkStepDart G hreg x i hpos hle)) =
      σ (dartSrc G (walkStepDart G hreg x i hpos hle)))
    (htgtOp : opinionAt G hreg t sigmaTilde (walkEndpoint G hreg t x)
        (dartTgt G (walkStepDart G hreg x i hpos hle)) =
      σ (dartTgt G (walkStepDart G hreg x i hpos hle)))
    (hsrcBall : dartSrc G (walkStepDart G hreg x i hpos hle) ∈
      ballFinset G hreg t x.1)
    (htgtBall : dartTgt G (walkStepDart G hreg x i hpos hle) ∈
      ballFinset G hreg t (walkEndpoint G hreg t x)) :
    hitByEdgeOn G hreg t sigmaTilde σ x i := by
  refine ⟨hpos, hle, ?_⟩
  set a := walkStepDart G hreg x i hpos hle with ha
  set endv := walkEndpoint G hreg t x
  change
    let a' := a
    let e := dartEdge G a'
    let endv' := endv
    ¬ SatisfiesEdge σ e ∧
      if a'.2 then
        opinionAt G hreg t sigmaTilde x.1 e.fst = σ e.fst ∧
        opinionAt G hreg t sigmaTilde endv' e.snd = σ e.snd ∧
        e.fst ∈ ballFinset G hreg t x.1 ∧
        e.snd ∈ ballFinset G hreg t endv'
      else
        opinionAt G hreg t sigmaTilde endv' e.fst = σ e.fst ∧
        opinionAt G hreg t sigmaTilde x.1 e.snd = σ e.snd ∧
        e.fst ∈ ballFinset G hreg t endv' ∧
        e.snd ∈ ballFinset G hreg t x.1
  dsimp only
  refine ⟨hrej, ?_⟩
  cases hcase : a with
  | mk r b =>
      cases b
      · simp [hcase, endv, dartSrc, dartTgt, dartEdge] at hsrcOp htgtOp hsrcBall htgtBall ⊢
        exact ⟨htgtOp, hsrcOp, htgtBall, hsrcBall⟩
      · simp [hcase, endv, dartSrc, dartTgt, dartEdge] at hsrcOp htgtOp hsrcBall htgtBall ⊢
        exact ⟨hsrcOp, htgtOp, hsrcBall, htgtBall⟩

omit [Fintype S] in
/-- `readCountSeatedOcc` as a sum of walk counts over endpoints: each endpoint `w` that seats `m`
and reads it with the specified value contributes all length-`k` walks from `m` to `w`. This is
the counting form of the seated marginal in equation (8). -/
theorem readCountSeatedOcc_eq_walkCount_sum [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) :
    readCountSeatedOcc G hreg t sigmaTilde k m a =
      ∑ w : V, walkCount G hreg k m w *
        (if opinionAt G hreg t sigmaTilde w m = a ∧
          m ∈ ballFinset G hreg t w then 1 else 0) := by
  classical
  let Q : V → Prop := fun w =>
    opinionAt G hreg t sigmaTilde w m = a ∧ m ∈ ballFinset G hreg t w
  unfold readCountSeatedOcc
  have hfib :
      ((Finset.univ : Finset (Fin k → Fin d)).filter
          (fun c => Q (walkEnd G hreg k m c))).card =
        ∑ w : V, (((Finset.univ : Finset (Fin k → Fin d)).filter
          (fun c => Q (walkEnd G hreg k m c))).filter
          (fun c => walkEnd G hreg k m c = w)).card :=
    Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin k → Fin d)).filter
        (fun c => Q (walkEnd G hreg k m c)))
      (t := (Finset.univ : Finset V))
      (f := fun c => walkEnd G hreg k m c)
      (fun c _ => Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hQ : Q w
  · rw [ite_eq_left hQ, mul_one]
    unfold walkCount
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc
      exact hc.2
    · intro hc
      exact ⟨by simpa [hc] using hQ, hc⟩
  · rw [ite_eq_right hQ, mul_zero]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [Finset.mem_filter] at hc
    exact hQ (by simpa [hc.2] using hc.1)

omit [Fintype S] in
/-- Prefix form of the seated read count. In equation (8) the prefix runs from the walk start
`u` to the step source `m`; walk-count symmetry turns it into `readCountSeatedOcc`, which counts
walks from `m` to `u`. -/
theorem readCountSeatedOcc_eq_prefix_walkCount_sum [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (k : ℕ) (m : V)
    (a : S) :
    readCountSeatedOcc G hreg t sigmaTilde k m a =
      ∑ u : V, walkCount G hreg k u m *
        (if opinionAt G hreg t sigmaTilde u m = a ∧
          m ∈ ballFinset G hreg t u then 1 else 0) := by
  rw [readCountSeatedOcc_eq_walkCount_sum G hreg t sigmaTilde k m a]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [walkCount_symm G hreg k u m]

omit [Fintype V] [Fintype S] in
/-- If every seated prefix marginal is at least `c0·d^{i−1}` and every seated suffix marginal is
at least `c0·d^{t−i}`, then
`2·unsatCount σ·(c0 d^{i−1})(c0 d^{t−i})` is at most the sum over rejecting darts `δ` of the
prefix count at `dartSrc δ` times the suffix count at `dartTgt δ`.
`rejectingDart_readCount_sum_le_sum_NiOn` compares this sum with the `NiOn` sum. -/
theorem rejectingDart_readCount_sum_ge [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (σ : Assignment V S)
    (i : ℕ) {c0 : ℝ}
    (hc0 : 0 < c0)
    (hpref : ∀ m : V, c0 * (d : ℝ) ^ (i - 1) ≤
      (readCountSeatedOcc G hreg t sigmaTilde (i - 1) m (σ m) : ℝ))
    (hsuf : ∀ m : V, c0 * (d : ℝ) ^ (t - i) ≤
      (readCountSeatedOcc G hreg t sigmaTilde (t - i) m (σ m) : ℝ)) :
    2 * (G.unsatCount σ : ℝ) *
        ((c0 * (d : ℝ) ^ (i - 1)) * (c0 * (d : ℝ) ^ (t - i))) ≤
      ∑ δ : Dart G,
        ((if ¬ SatisfiesEdge σ (dartEdge G δ) then 1 else 0 : ℕ) : ℝ) *
        ((readCountSeatedOcc G hreg t sigmaTilde (i - 1)
            (dartSrc G δ) (σ (dartSrc G δ)) : ℝ) *
          (readCountSeatedOcc G hreg t sigmaTilde (t - i)
            (dartTgt G δ) (σ (dartTgt G δ)) : ℝ)) := by
  classical
  set prefFloor : ℝ := c0 * (d : ℝ) ^ (i - 1)
  set sufFloor : ℝ := c0 * (d : ℝ) ^ (t - i)
  have hprefFloor0 : 0 ≤ prefFloor := by
    dsimp [prefFloor]
    positivity
  have hsufFloor0 : 0 ≤ sufFloor := by
    dsimp [sufFloor]
    positivity
  let rejectIndicator : Dart G → ℕ := fun δ =>
    if ¬ SatisfiesEdge σ (dartEdge G δ) then 1 else 0
  have hterm : ∀ δ : Dart G,
      (rejectIndicator δ : ℝ) * (prefFloor * sufFloor) ≤
        (rejectIndicator δ : ℝ) *
          ((readCountSeatedOcc G hreg t sigmaTilde (i - 1)
              (dartSrc G δ) (σ (dartSrc G δ)) : ℝ) *
            (readCountSeatedOcc G hreg t sigmaTilde (t - i)
              (dartTgt G δ) (σ (dartTgt G δ)) : ℝ)) := by
    intro δ
    apply mul_le_mul_of_nonneg_left
    · apply mul_le_mul
      · simpa [prefFloor] using hpref (dartSrc G δ)
      · simpa [sufFloor] using hsuf (dartTgt G δ)
      · exact hsufFloor0
      · exact_mod_cast Nat.zero_le
          (readCountSeatedOcc G hreg t sigmaTilde (i - 1)
            (dartSrc G δ) (σ (dartSrc G δ)))
    · exact_mod_cast Nat.zero_le (rejectIndicator δ)
  have hsumTerm :
      (∑ δ : Dart G, (rejectIndicator δ : ℝ) * (prefFloor * sufFloor)) ≤
        ∑ δ : Dart G, (rejectIndicator δ : ℝ) *
          ((readCountSeatedOcc G hreg t sigmaTilde (i - 1)
              (dartSrc G δ) (σ (dartSrc G δ)) : ℝ) *
            (readCountSeatedOcc G hreg t sigmaTilde (t - i)
              (dartTgt G δ) (σ (dartTgt G δ)) : ℝ)) :=
    Finset.sum_le_sum fun δ _ => hterm δ
  have hnat : (∑ δ : Dart G, rejectIndicator δ) = 2 * G.unsatCount σ := by
    dsimp [rejectIndicator]
    rw [Finset.sum_boole, ← Fintype.card_subtype]
    have hcard :
        Fintype.card {δ : Dart G // ¬ SatisfiesEdge σ (dartEdge G δ)} =
          2 * G.unsatCount σ := by
      let e :
          {δ : Dart G // ¬ SatisfiesEdge σ (dartEdge G δ)} ≃
            ({r : Occ G // ¬ SatisfiesEdge σ (occAt G r)} × Bool) :=
        { toFun := fun δ => (⟨δ.1.1, δ.2⟩, δ.1.2)
          invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
          left_inv := by
            intro δ
            cases δ with
            | mk δ hδ =>
                cases δ with
                | mk r b => rfl
          right_inv := by
            intro p
            cases p with
            | mk r b =>
                cases r with
                | mk r hr => rfl }
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
      rw [card_occ_subtype (G := G) (p := fun e => ¬ SatisfiesEdge σ e)]
      unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges
      ring
    exact hcard
  have hsum :
      (∑ δ : Dart G, (rejectIndicator δ : ℝ)) =
        2 * (G.unsatCount σ : ℝ) := by
    exact_mod_cast hnat
  calc
    2 * (G.unsatCount σ : ℝ) *
        ((c0 * (d : ℝ) ^ (i - 1)) * (c0 * (d : ℝ) ^ (t - i)))
        = (∑ δ : Dart G, (rejectIndicator δ : ℝ)) * (prefFloor * sufFloor) := by
          rw [hsum]
    _ = ∑ δ : Dart G, (rejectIndicator δ : ℝ) * (prefFloor * sufFloor) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ δ : Dart G, (rejectIndicator δ : ℝ) *
        ((readCountSeatedOcc G hreg t sigmaTilde (i - 1)
            (dartSrc G δ) (σ (dartSrc G δ)) : ℝ) *
          (readCountSeatedOcc G hreg t sigmaTilde (t - i)
            (dartTgt G δ) (σ (dartTgt G δ)) : ℝ)) := hsumTerm

omit [Fintype S] [DecidableEq S] in
/-- **Weighted split at step `i`.** Cutting a length-`t` occurrence walk at step `i`, a weight
depending on the start vertex, the traversed dart and the endpoint factors into

* a length-`i-1` prefix count into the dart source,
* the middle outgoing dart, and
* a length-`t-i` suffix count out of the dart target.

This is the counting identity behind Dinur's equation (8), before the weights are specialized
to the rejecting-dart and seated-reading indicators. -/
theorem sum_walkSpace_stepDart_start_endpoint (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ) (i : ℕ) (hpos : 0 < i) (hle : i ≤ t)
    (W : Dart G → ℝ) (A B : V → Dart G → ℝ) :
    (∑ x ∈ walkSpace G hreg t,
        W (walkStepDart G hreg x i hpos hle) *
          A x.1 (walkStepDart G hreg x i hpos hle) *
          B (walkEndpoint G hreg t x) (walkStepDart G hreg x i hpos hle))
      =
        ∑ δ : Dart G, W δ *
          ((∑ u : V, (walkCount G hreg (i - 1) u (dartSrc G δ) : ℝ) * A u δ) *
            (∑ v : V, (walkCount G hreg (t - i) (dartTgt G δ) v : ℝ) * B v δ)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, t = (i - 1) + (m + 1) := ⟨t - i, by omega⟩
  subst hm
  have htmi : (i - 1 + (m + 1)) - i = m := by omega
  rw [walkSpace, Finset.sum_sigma]
  have hsplit : ∀ start : V,
      (∑ c : Fin (i - 1 + (m + 1)) → Fin d,
          W (walkStepDart G hreg ⟨start, c⟩ i hpos hle) *
            A start (walkStepDart G hreg ⟨start, c⟩ i hpos hle) *
            B (walkEndpoint G hreg (i - 1 + (m + 1)) ⟨start, c⟩)
              (walkStepDart G hreg ⟨start, c⟩ i hpos hle))
        =
          ∑ p : Fin (i - 1) → Fin d, ∑ q : Fin (m + 1) → Fin d,
            let src := walkEnd G hreg (i - 1) start p
            let δ := dartAt G hreg src (q 0)
            W δ * A start δ * B (walkEnd G hreg (m + 1) src q) δ := by
    intro start
    rw [← Equiv.sum_comp (Fin.appendEquiv (i - 1) (m + 1))
      (fun c : Fin (i - 1 + (m + 1)) → Fin d =>
        W (walkStepDart G hreg ⟨start, c⟩ i hpos hle) *
          A start (walkStepDart G hreg ⟨start, c⟩ i hpos hle) *
          B (walkEndpoint G hreg (i - 1 + (m + 1)) ⟨start, c⟩)
            (walkStepDart G hreg ⟨start, c⟩ i hpos hle))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    have happ : Fin.appendEquiv (i - 1) (m + 1) (p, q) = Fin.append p q := by
      funext a
      rw [Fin.appendEquiv_apply]
    have hstep :
        walkStepDart G hreg ⟨start, Fin.appendEquiv (i - 1) (m + 1) (p, q)⟩ i
            hpos hle =
          dartAt G hreg (walkEnd G hreg (i - 1) start p) (q 0) := by
      unfold walkStepDart walkVertex
      dsimp only
      congr 2
      · funext r
        rw [happ,
          show (⟨r.1, by omega⟩ : Fin (i - 1 + (m + 1))) =
              Fin.castAdd (m + 1) r from by
            apply Fin.ext
            simp,
          Fin.append_left]
      · rw [happ,
          show (⟨i - 1, by omega⟩ : Fin (i - 1 + (m + 1))) =
              Fin.natAdd (i - 1) 0 from by
            apply Fin.ext
            simp,
          Fin.append_right]
    have hend :
        walkEndpoint G hreg (i - 1 + (m + 1))
            ⟨start, Fin.appendEquiv (i - 1) (m + 1) (p, q)⟩ =
          walkEnd G hreg (m + 1) (walkEnd G hreg (i - 1) start p) q := by
      unfold walkEndpoint
      rw [happ]
      exact walkEnd_append G hreg (i - 1) (m + 1) start p q
    rw [hstep, hend]
  rw [Finset.sum_congr rfl (fun start _ => hsplit start)]
  have htail : ∀ (start : V) (p : Fin (i - 1) → Fin d),
      (∑ q : Fin (m + 1) → Fin d,
          let src := walkEnd G hreg (i - 1) start p
          let δ := dartAt G hreg src (q 0)
          W δ * A start δ * B (walkEnd G hreg (m + 1) src q) δ)
        =
          ∑ mid : Fin d, ∑ tail : Fin m → Fin d,
            let src := walkEnd G hreg (i - 1) start p
            let δ := dartAt G hreg src mid
            W δ * A start δ * B (walkEnd G hreg m (dartTgt G δ) tail) δ := by
    intro start p
    have hstepWalk :
        (∑ q : Fin (m + 1) → Fin d,
            let src := walkEnd G hreg (i - 1) start p
            let δ := dartAt G hreg src (q 0)
            W δ * A start δ * B (walkEnd G hreg (m + 1) src q) δ)
          =
            ∑ q : Fin (m + 1) → Fin d,
              let src := walkEnd G hreg (i - 1) start p
              let δ := dartAt G hreg src (q 0)
              W δ * A start δ *
                B (walkEnd G hreg m (dartTgt G δ) (fun j : Fin m => q (Fin.succ j))) δ := by
      refine Finset.sum_congr rfl fun q _ => ?_
      have hwalk :
          walkEnd G hreg (m + 1) (walkEnd G hreg (i - 1) start p) q =
            walkEnd G hreg m
              (dartTgt G (dartAt G hreg (walkEnd G hreg (i - 1) start p) (q 0)))
              (fun j : Fin m => q (Fin.succ j)) := by
        rw [walkEnd_succ]
      dsimp only
      rw [hwalk]
    rw [hstepWalk]
    change
      (∑ q : Fin (m + 1) → Fin d,
          let src := walkEnd G hreg (i - 1) start p
          let δ := dartAt G hreg src (choiceSuccEquiv q).1
          W δ * A start δ * B (walkEnd G hreg m (dartTgt G δ) (choiceSuccEquiv q).2) δ)
        =
          ∑ mid : Fin d, ∑ tail : Fin m → Fin d,
            let src := walkEnd G hreg (i - 1) start p
            let δ := dartAt G hreg src mid
            W δ * A start δ * B (walkEnd G hreg m (dartTgt G δ) tail) δ
    rw [Equiv.sum_comp (choiceSuccEquiv (n := m) (d := d))
      (fun mt : Fin d × (Fin m → Fin d) =>
        let src := walkEnd G hreg (i - 1) start p
        let δ := dartAt G hreg src mt.1
        W δ * A start δ * B (walkEnd G hreg m (dartTgt G δ) mt.2) δ)]
    rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun start _ =>
    Finset.sum_congr rfl (fun p _ => htail start p))]
  have hsuf : ∀ (start : V) (p : Fin (i - 1) → Fin d) (mid : Fin d),
      (∑ tail : Fin m → Fin d,
          let src := walkEnd G hreg (i - 1) start p
          let δ := dartAt G hreg src mid
          W δ * A start δ * B (walkEnd G hreg m (dartTgt G δ) tail) δ)
        =
          let src := walkEnd G hreg (i - 1) start p
          let δ := dartAt G hreg src mid
          W δ * A start δ *
            (∑ v : V, (walkCount G hreg m (dartTgt G δ) v : ℝ) * B v δ) := by
    intro start p mid
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    exact sum_choices_by_walkEnd G hreg m
      (dartTgt G (dartAt G hreg (walkEnd G hreg (i - 1) start p) mid))
      (fun v => B v (dartAt G hreg (walkEnd G hreg (i - 1) start p) mid))
  rw [Finset.sum_congr rfl (fun start _ =>
    Finset.sum_congr rfl (fun p _ =>
      Finset.sum_congr rfl (fun mid _ => hsuf start p mid)))]
  have hpref : ∀ start : V,
      (∑ p : Fin (i - 1) → Fin d, ∑ mid : Fin d,
          let src := walkEnd G hreg (i - 1) start p
          let δ := dartAt G hreg src mid
          W δ * A start δ *
            (∑ v : V, (walkCount G hreg m (dartTgt G δ) v : ℝ) * B v δ))
        =
          ∑ src : V, (walkCount G hreg (i - 1) start src : ℝ) *
            ∑ mid : Fin d,
              let δ := dartAt G hreg src mid
              W δ * A start δ *
                (∑ v : V, (walkCount G hreg m (dartTgt G δ) v : ℝ) * B v δ) := by
    intro start
    exact sum_choices_by_walkEnd G hreg (i - 1) start
      (fun src => ∑ mid : Fin d,
        let δ := dartAt G hreg src mid
        W δ * A start δ *
          (∑ v : V, (walkCount G hreg m (dartTgt G δ) v : ℝ) * B v δ))
  rw [Finset.sum_congr rfl (fun start _ => hpref start)]
  have hsourceToDart : ∀ start : V,
      (∑ src : V, (walkCount G hreg (i - 1) start src : ℝ) *
          ∑ mid : Fin d,
            let δ := dartAt G hreg src mid
            W δ * A start δ *
              (∑ v : V, (walkCount G hreg m (dartTgt G δ) v : ℝ) * B v δ))
        =
          ∑ δ : Dart G,
            (walkCount G hreg (i - 1) start (dartSrc G δ) : ℝ) *
              (W δ * A start δ *
                (∑ v : V, (walkCount G hreg m (dartTgt G δ) v : ℝ) * B v δ)) := by
    intro start
    rw [Finset.sum_congr rfl (fun src _ => by rw [Finset.mul_sum])]
    simpa only [dartAt_src] using sum_dartAt_eq_sum_dart G hreg
      (fun δ => (walkCount G hreg (i - 1) start (dartSrc G δ) : ℝ) *
        (W δ * A start δ *
          (∑ v : V, (walkCount G hreg m (dartTgt G δ) v : ℝ) * B v δ)))
  rw [Finset.sum_congr rfl (fun start _ => hsourceToDart start)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [htmi]
  set pref : ℝ :=
    ∑ u : V, (walkCount G hreg (i - 1) u (dartSrc G δ) : ℝ) * A u δ
  set suf : ℝ :=
    ∑ v : V, (walkCount G hreg m (dartTgt G δ) v : ℝ) * B v δ
  have hleft :
      (∑ start : V,
          (walkCount G hreg (i - 1) start (dartSrc G δ) : ℝ) *
            (W δ * A start δ * suf)) =
        W δ * (pref * suf) := by
    set C : ℝ := W δ * suf with hC
    calc
      (∑ start : V,
          (walkCount G hreg (i - 1) start (dartSrc G δ) : ℝ) *
            (W δ * A start δ * suf))
          = ∑ start : V, C *
                ((walkCount G hreg (i - 1) start (dartSrc G δ) : ℝ) * A start δ) := by
            refine Finset.sum_congr rfl fun start _ => ?_
            rw [hC]
            ring
      _ = C * pref := by
            dsimp [pref]
            rw [Finset.mul_sum]
      _ = W δ * (pref * suf) := by
            rw [hC]
            ring
  exact hleft

omit [Fintype S] in
/-- The rejecting-dart sum of `rejectingDart_readCount_sum_ge` is at most the `NiOn` sum. Proof:
`sum_walkSpace_stepDart_start_endpoint` with the rejecting-dart indicator and the two
seated-reading indicators as weights, then `hitByEdgeOn_of_stepDart_src_tgt` pointwise. -/
theorem rejectingDart_readCount_sum_le_sum_NiOn [Nonempty S] (G : ConstraintGraph V S)
    {d : ℕ} (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) (σ : Assignment V S)
    (i : ℕ) (hpos : 0 < i) (hle : i ≤ t) :
      ∑ δ : Dart G,
        ((if ¬ SatisfiesEdge σ (dartEdge G δ) then 1 else 0 : ℕ) : ℝ) *
        ((readCountSeatedOcc G hreg t sigmaTilde (i - 1)
            (dartSrc G δ) (σ (dartSrc G δ)) : ℝ) *
          (readCountSeatedOcc G hreg t sigmaTilde (t - i)
            (dartTgt G δ) (σ (dartTgt G δ)) : ℝ))
        ≤
      ∑ x ∈ walkSpace G hreg t, (NiOn G hreg t sigmaTilde σ x i : ℝ) := by
  classical
  let W : Dart G → ℝ := fun δ =>
    ((if ¬ SatisfiesEdge σ (dartEdge G δ) then 1 else 0 : ℕ) : ℝ)
  let A : V → Dart G → ℝ := fun u δ =>
    ((if opinionAt G hreg t sigmaTilde u (dartSrc G δ) = σ (dartSrc G δ) ∧
        dartSrc G δ ∈ ballFinset G hreg t u then 1 else 0 : ℕ) : ℝ)
  let B : V → Dart G → ℝ := fun v δ =>
    ((if opinionAt G hreg t sigmaTilde v (dartTgt G δ) = σ (dartTgt G δ) ∧
        dartTgt G δ ∈ ballFinset G hreg t v then 1 else 0 : ℕ) : ℝ)
  have hpref : ∀ δ : Dart G,
      (readCountSeatedOcc G hreg t sigmaTilde (i - 1)
          (dartSrc G δ) (σ (dartSrc G δ)) : ℝ) =
        ∑ u : V, (walkCount G hreg (i - 1) u (dartSrc G δ) : ℝ) * A u δ := by
    intro δ
    dsimp [A]
    exact_mod_cast readCountSeatedOcc_eq_prefix_walkCount_sum G hreg t sigmaTilde
      (i - 1) (dartSrc G δ) (σ (dartSrc G δ))
  have hsuf : ∀ δ : Dart G,
      (readCountSeatedOcc G hreg t sigmaTilde (t - i)
          (dartTgt G δ) (σ (dartTgt G δ)) : ℝ) =
        ∑ v : V, (walkCount G hreg (t - i) (dartTgt G δ) v : ℝ) * B v δ := by
    intro δ
    dsimp [B]
    exact_mod_cast readCountSeatedOcc_eq_walkCount_sum G hreg t sigmaTilde
      (t - i) (dartTgt G δ) (σ (dartTgt G δ))
  have hsplit := sum_walkSpace_stepDart_start_endpoint G hreg t i hpos hle W A B
  calc
    ∑ δ : Dart G,
        ((if ¬ SatisfiesEdge σ (dartEdge G δ) then 1 else 0 : ℕ) : ℝ) *
        ((readCountSeatedOcc G hreg t sigmaTilde (i - 1)
            (dartSrc G δ) (σ (dartSrc G δ)) : ℝ) *
          (readCountSeatedOcc G hreg t sigmaTilde (t - i)
            (dartTgt G δ) (σ (dartTgt G δ)) : ℝ))
        =
      ∑ δ : Dart G, W δ *
        ((∑ u : V, (walkCount G hreg (i - 1) u (dartSrc G δ) : ℝ) * A u δ) *
          (∑ v : V, (walkCount G hreg (t - i) (dartTgt G δ) v : ℝ) * B v δ)) := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          dsimp [W]
          rw [hpref δ, hsuf δ]
    _ =
      ∑ x ∈ walkSpace G hreg t,
        W (walkStepDart G hreg x i hpos hle) *
          A x.1 (walkStepDart G hreg x i hpos hle) *
          B (walkEndpoint G hreg t x) (walkStepDart G hreg x i hpos hle) := hsplit.symm
    _ ≤ ∑ x ∈ walkSpace G hreg t, (NiOn G hreg t sigmaTilde σ x i : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          set δ := walkStepDart G hreg x i hpos hle with hδ
          by_cases hrej : ¬ SatisfiesEdge σ (dartEdge G δ)
          · by_cases hsrc :
                opinionAt G hreg t sigmaTilde x.1 (dartSrc G δ) = σ (dartSrc G δ) ∧
                  dartSrc G δ ∈ ballFinset G hreg t x.1
            · by_cases htgt :
                  opinionAt G hreg t sigmaTilde (walkEndpoint G hreg t x) (dartTgt G δ) =
                      σ (dartTgt G δ) ∧
                    dartTgt G δ ∈ ballFinset G hreg t (walkEndpoint G hreg t x)
              · have hhit : hitByEdgeOn G hreg t sigmaTilde σ x i :=
                  hitByEdgeOn_of_stepDart_src_tgt G hreg t sigmaTilde σ x i hpos hle
                    (by simpa [hδ] using hrej)
                    (by simpa [hδ] using hsrc.1)
                    (by simpa [hδ] using htgt.1)
                    (by simpa [hδ] using hsrc.2)
                    (by simpa [hδ] using htgt.2)
                dsimp [W, A, B]
                rw [hδ, ite_eq_left hrej, ite_eq_left hsrc, ite_eq_left htgt]
                unfold NiOn
                rw [ite_eq_left hhit]
                norm_num
              · dsimp [W, A, B]
                rw [hδ, ite_eq_left hrej, ite_eq_left hsrc, ite_eq_right htgt]
                norm_num
            · dsimp [W, A, B]
              rw [hδ, ite_eq_left hrej, ite_eq_right hsrc]
              norm_num
          · dsimp [W, A, B]
            rw [hδ, ite_eq_right hrej]
            norm_num

omit [Fintype S] in
/-- **Equation (8), lower-bound form.** Let `1 ≤ i ≤ t`, `0 < d`, `c0 > 0` and let `σ` be any
assignment. If for every vertex `m` the seated prefix marginal `readCountSeatedOcc (i−1) m (σ m)`
is at least `c0·d^{i−1}` and the suffix marginal `readCountSeatedOcc (t−i) m (σ m)` is at least
`c0·d^{t−i}`, then `c0²·(G.unsatFracOn σ) ≤ expectNiOcc σ i`.

The proof reindexes the walk choices as prefix / step-`i` dart / suffix, groups by the middle
dart, matches the prefix orientation to `readCountSeatedOcc` via `walkCount_symm` (see the module
docstring), counts both dart orientations of each rejecting occurrence (weight `2·unsatCount`),
and normalises with `d^{i−1}·d^{t−i} = d^{t−1}` and `d·|V| = 2·numEdges`. -/
theorem expectNiOcc_ge_of_marginals [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t))
    (σ : Assignment V S) (i : ℕ) (hi1 : 1 ≤ i) (hit : i ≤ t) (hd : 0 < d)
    {c0 : ℝ} (hc0 : 0 < c0)
    (hpref : ∀ m : V, c0 * (d : ℝ) ^ (i - 1) ≤
      (readCountSeatedOcc G hreg t sigmaTilde (i - 1) m (σ m) : ℝ))
    (hsuf : ∀ m : V, c0 * (d : ℝ) ^ (t - i) ≤
      (readCountSeatedOcc G hreg t sigmaTilde (t - i) m (σ m) : ℝ)) :
    c0 ^ 2 * G.unsatFracOn σ ≤ expectNiOcc G hreg t sigmaTilde σ i := by
  classical
  have hpos : 0 < i := by omega
  by_cases hVzero : Fintype.card V = 0
  · have hnumEdges : G.numEdges = 0 := by
      have hhand := handshake_regular G hreg
      rw [hVzero, mul_zero] at hhand
      omega
    have hunsat : G.unsatCount σ = 0 := by
      unfold ConstraintGraph.unsatCount ConstraintGraph.unsatEdges
      have hedges : G.edges = 0 := by
        unfold ConstraintGraph.numEdges at hnumEdges
        exact Multiset.card_eq_zero.mp hnumEdges
      rw [hedges]
      simp
    have hfrac : G.unsatFracOn σ = 0 := by
      unfold ConstraintGraph.unsatFracOn
      rw [hunsat, hnumEdges]
      norm_num
    have hexpNonneg : 0 ≤ expectNiOcc G hreg t sigmaTilde σ i := by
      unfold expectNiOcc
      positivity
    simpa [hfrac] using hexpNonneg
  · have hVposNat : 0 < Fintype.card V := Nat.pos_of_ne_zero hVzero
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVposNat
    have hedgeLower :=
      rejectingDart_readCount_sum_ge G hreg t sigmaTilde σ i hc0 hpref hsuf
    have hhitUpper :=
      rejectingDart_readCount_sum_le_sum_NiOn G hreg t sigmaTilde σ i hpos hit
    have hnumLower :
        2 * (G.unsatCount σ : ℝ) *
            ((c0 * (d : ℝ) ^ (i - 1)) * (c0 * (d : ℝ) ^ (t - i))) ≤
          ∑ x ∈ walkSpace G hreg t, (NiOn G hreg t sigmaTilde σ x i : ℝ) :=
      le_trans hedgeLower hhitUpper
    have hpowProd :
        ((c0 * (d : ℝ) ^ (i - 1)) * (c0 * (d : ℝ) ^ (t - i))) =
          c0 ^ 2 * (d : ℝ) ^ (t - 1) := by
      calc
        ((c0 * (d : ℝ) ^ (i - 1)) * (c0 * (d : ℝ) ^ (t - i)))
            = c0 ^ 2 * ((d : ℝ) ^ (i - 1) * (d : ℝ) ^ (t - i)) := by ring
        _ = c0 ^ 2 * (d : ℝ) ^ ((i - 1) + (t - i)) := by rw [pow_add]
        _ = c0 ^ 2 * (d : ℝ) ^ (t - 1) := by
              congr 2
              omega
    rw [hpowProd] at hnumLower
    have hwalkCardPos : (0 : ℝ) < ((walkSpace G hreg t).card : ℝ) := by
      rw [walkSpace_card G hreg t]
      positivity
    have hscale :
        (1 / ((walkSpace G hreg t).card : ℝ)) *
            (2 * (G.unsatCount σ : ℝ) * (c0 ^ 2 * (d : ℝ) ^ (t - 1))) ≤
          (1 / ((walkSpace G hreg t).card : ℝ)) *
            ∑ x ∈ walkSpace G hreg t, (NiOn G hreg t sigmaTilde σ x i : ℝ) := by
      exact mul_le_mul_of_nonneg_left hnumLower (by positivity)
    have hhand : (d : ℝ) * (Fintype.card V : ℝ) = 2 * (G.numEdges : ℝ) := by
      have := handshake_regular G hreg
      exact_mod_cast this
    have hnumEdgesPos : (0 : ℝ) < (G.numEdges : ℝ) := by
      have htwo : (0 : ℝ) < 2 * (G.numEdges : ℝ) := by
        rw [← hhand]
        positivity
      nlinarith
    have hnumEdgesNe : (G.numEdges : ℝ) ≠ 0 := hnumEdgesPos.ne'
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hpowNe : ((d : ℝ) ^ (t - 1)) ≠ 0 := by positivity
    have hpowt : (d : ℝ) ^ t = (d : ℝ) ^ (t - 1) * (d : ℝ) := by
      rw [← pow_succ]
      congr 1
      omega
    have hden :
        ((Fintype.card V * d ^ t : ℕ) : ℝ) =
          (d : ℝ) ^ (t - 1) * (2 * (G.numEdges : ℝ)) := by
      push_cast
      rw [hpowt, ← hhand]
      ring
    have hnormalize :
        (1 / ((walkSpace G hreg t).card : ℝ)) *
            (2 * (G.unsatCount σ : ℝ) * (c0 ^ 2 * (d : ℝ) ^ (t - 1))) =
          c0 ^ 2 * G.unsatFracOn σ := by
      rw [walkSpace_card G hreg t, hden, ConstraintGraph.unsatFracOn]
      field_simp [hnumEdgesNe, hpowNe]
    calc
      c0 ^ 2 * G.unsatFracOn σ
          = (1 / ((walkSpace G hreg t).card : ℝ)) *
              (2 * (G.unsatCount σ : ℝ) * (c0 ^ 2 * (d : ℝ) ^ (t - 1))) := hnormalize.symm
      _ ≤ (1 / ((walkSpace G hreg t).card : ℝ)) *
            ∑ x ∈ walkSpace G hreg t, (NiOn G hreg t sigmaTilde σ x i : ℝ) := hscale
      _ = expectNiOcc G hreg t sigmaTilde σ i := by rfl

/-! ## Per-index bound at the popular opinion -/

/-- **Per-index first moment at the popular opinion.** `expectNiOcc_ge_of_marginals` at
`anchor := popularOpinion G hreg t sigmaTilde`, combined with `eq9_anchor_uniform`: there are
`τ ∈ (0,1)` and `n₀` such that every middle-window index `i` satisfying the size, move and radius
conditions of `eq9_anchor_uniform` has

  `((τ/(4|S|))²) · unsatFracOn(anchor) ≤ expectNiOcc(anchor) i`.

As in `eq9_anchor_uniform`, `n₀` is chosen after `t`, so the statement alone does not exclude a
vacuous choice; `expectNcountOcc_anchor_ge_uniform` gives `τ, n₀` independent of `t`. -/
theorem expectNiOcc_anchor_ge_uniform [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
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
          ((τ / (4 * (Fintype.card S : ℝ))) ^ 2) *
              G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤
            expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i := by
  have hd : 0 < d := by omega
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨τ, hτ0, hτ1, n₀, H⟩ :=
    eq9_anchor_uniform G hreg hloops hd2 t sigmaTilde hc hS
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro i hiP1 hn0P hwP1 hwP2 hmoveP hradP hiS1 hn0S hwS1 hwS2 hmoveS hradS
  obtain ⟨hpref, hsuf⟩ :=
    H i hiP1 hn0P hwP1 hwP2 hmoveP hradP hiS1 hn0S hwS1 hwS2 hmoveS hradS
  have hi1 : 1 ≤ i := by omega
  have hit : i ≤ t := by omega
  have hc0 : (0 : ℝ) < τ / (4 * (Fintype.card S : ℝ)) := by positivity
  exact expectNiOcc_ge_of_marginals G hreg t sigmaTilde
    (popularOpinion G hreg t sigmaTilde) i hi1 hit hd hc0 hpref hsuf

/-! ## The first moment -/

/-- `expectNcountOcc` at the popular opinion equals the average
`∑_x (1/|walkSpace|)·Ncount x` appearing in the hypothesis `hEN` of
`UNSAT_power_ge_amplified_of_moments` (via `Ncount_eq_on`). -/
theorem expectNcountOcc_popularOpinion_eq [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) :
    expectNcountOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) =
      ∑ x ∈ walkSpace G hreg t,
        (1 / ((walkSpace G hreg t).card : ℝ)) *
          ((Ncount G hreg t sigmaTilde x : ℝ)) := by
  classical
  unfold expectNcountOcc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Ncount_eq_on G hreg t sigmaTilde x]

/-- **First moment at the popular opinion.** There are `τ ∈ (0,1)` and `n₀` such that, if
`t ≥ 4` and every middle-window index satisfies the side conditions of equation (9), then

  `c1 · √t · unsatFracOn(anchor) ≤ expectNcountOcc(anchor)`,   `c1 := ((τ/(4|S|))²)/2`,

with `anchor := popularOpinion G hreg t sigmaTilde`. Proof: sum
`expectNiOcc_anchor_ge_uniform` over the middle window (`expectNcountOcc_eq_sum_expectNiOcc`)
and apply `hwin_of_card`. Rewriting with `expectNcountOcc_popularOpinion_eq` gives the `Ncount`
form of `UNSAT_power_ge_amplified_of_moments`. Here `n₀` is chosen after `t`;
`expectNcountOcc_anchor_ge_uniform` is the version with `τ, n₀` independent of `t`. -/
theorem expectNcountOcc_anchor_ge [Nonempty S] (G : ConstraintGraph V S) {d : ℕ}
    (hreg : G.IsRegular d) (hloops : G.HasSelfLoops) (hd2 : 2 ≤ d) (t : ℕ)
    (sigmaTilde : Assignment V (BallAlphabet (S := S) d t)) {c : ℝ} (hc : moveProb d < c)
    (hS : 2 * moveProb d * (1 - moveProb d) / (c - moveProb d) ^ 2
          ≤ 1 / (2 * (Fintype.card S : ℝ))) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ n₀ : ℝ, 4 ≤ t →
      (∀ i ∈ PoweringData.middleWindow t,
          (1 ≤ i - 1) ∧
          (n₀ < ((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ)) ∧
          (((i - 1 : ℕ) : ℝ) - Real.sqrt ((i - 1 : ℕ) : ℝ) ≤ (ballRadius t : ℝ)) ∧
          ((ballRadius t : ℝ) < ((i - 1 : ℕ) : ℝ) + Real.sqrt ((i - 1 : ℕ) : ℝ)) ∧
          (((i - 1 : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
              / ((ballRadius t : ℝ) - moveProb d * ((i - 1 : ℕ) : ℝ)) ^ 2
            ≤ τ / (4 * (Fintype.card S : ℝ))) ∧
          (moveProb d * ((i - 1 : ℕ) : ℝ) < (ballRadius t : ℝ)) ∧
          (1 ≤ t - i) ∧
          (n₀ < ((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ)) ∧
          (((t - i : ℕ) : ℝ) - Real.sqrt ((t - i : ℕ) : ℝ) ≤ (ballRadius t : ℝ)) ∧
          ((ballRadius t : ℝ) < ((t - i : ℕ) : ℝ) + Real.sqrt ((t - i : ℕ) : ℝ)) ∧
          (((t - i : ℕ) : ℝ) * moveProb d * (1 - moveProb d)
              / ((ballRadius t : ℝ) - moveProb d * ((t - i : ℕ) : ℝ)) ^ 2
            ≤ τ / (4 * (Fintype.card S : ℝ))) ∧
          (moveProb d * ((t - i : ℕ) : ℝ) < (ballRadius t : ℝ))) →
        (((τ / (4 * (Fintype.card S : ℝ))) ^ 2) / 2) * Real.sqrt t *
            G.unsatFracOn (popularOpinion G hreg t sigmaTilde) ≤
          expectNcountOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) := by
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := by
    have : 0 < Fintype.card S := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨τ, hτ0, hτ1, n₀, H⟩ :=
    expectNiOcc_anchor_ge_uniform G hreg hloops hd2 t sigmaTilde hc hS
  refine ⟨τ, hτ0, hτ1, n₀, ?_⟩
  intro ht hside
  set c0 : ℝ := τ / (4 * (Fintype.card S : ℝ)) with hc0def
  have hc0 : 0 < c0 := by rw [hc0def]; positivity
  set ρ : ℝ := G.unsatFracOn (popularOpinion G hreg t sigmaTilde) with hρdef
  have hρ0 : 0 ≤ ρ := G.unsatFracOn_nonneg _
  -- Per-index anchor bound on the middle window (`expectNiOcc_anchor_ge_uniform`).
  have hper : ∀ i ∈ PoweringData.middleWindow t,
      c0 ^ 2 * ρ ≤ expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i := by
    intro i hi
    obtain ⟨hiP1, hn0P, hwP1, hwP2, hmoveP, hradP, hiS1, hn0S, hwS1, hwS2, hmoveS, hradS⟩ :=
      hside i hi
    exact H i hiP1 hn0P hwP1 hwP2 hmoveP hradP hiS1 hn0S hwS1 hwS2 hmoveS hradS
  -- Sum over the middle window.
  rw [expectNcountOcc_eq_sum_expectNiOcc]
  have hsum : ∑ i ∈ PoweringData.middleWindow t,
        (c0 ^ 2 * ρ) ≤
      ∑ i ∈ PoweringData.middleWindow t,
        expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i :=
    Finset.sum_le_sum hper
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  -- Window cardinality arithmetic: (c0²/2)·√t ≤ c0²·|mw|.
  have hwin : (c0 ^ 2 / 2) * Real.sqrt t ≤ c0 ^ 2 * ((PoweringData.middleWindow t).card : ℝ) :=
    PoweringData.hwin_of_card c0 t ht hc0
  have hstep : (c0 ^ 2 / 2) * Real.sqrt t * ρ ≤
      ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := by
    have := mul_le_mul_of_nonneg_right hwin hρ0
    calc (c0 ^ 2 / 2) * Real.sqrt t * ρ = ((c0 ^ 2 / 2) * Real.sqrt t) * ρ := by ring
      _ ≤ (c0 ^ 2 * ((PoweringData.middleWindow t).card : ℝ)) * ρ := this
      _ = ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := by ring
  calc (c0 ^ 2 / 2) * Real.sqrt t * ρ
      ≤ ((PoweringData.middleWindow t).card : ℝ) * (c0 ^ 2 * ρ) := hstep
    _ ≤ ∑ i ∈ PoweringData.middleWindow t,
          expectNiOcc G hreg t sigmaTilde (popularOpinion G hreg t sigmaTilde) i := hsum

end MultisetPowering
end ConstraintGraph
end
end PCP.Dinur
