import Games.FeigeKilian.RandomGraph
import Games.FeigeKilian.CleverOrientation
import Games.FeigeKilian.Digit.Softness
import PCP.DinurReingold.Codes.Assembly

/-!
# Feige--Kilian: the Margulis--Gabber--Galil lift as an explicit expander

Section 5.1 of Feige--Kilian uses random regular graphs, which require the configuration-model
counting estimates.  This file works instead with a fully explicit graph: the simple 8-regular
`ZMod 5` lift of the Margulis--Gabber--Galil (MGG) graph, `PCP.DinurReingold.MGGLift.liftGraph`.
It proves the small-set expansion bound that Lemma 15 of the paper needs, and from it the
`Y`-softness of the orientation game and of its digitized version on this graph.

The lift is presented as an edge-indexed `TannerCode.RegularGraph`; `regularGraphToSimpleGraph`
forgets the edge indexing.  For a graph without parallel edges this is an exact reindexing: the two
darts of every edge are identified with the darts of the simple graph.  The no-parallel hypothesis
is used only for injectivity; looplessness is already part of `TannerCode.RegularGraph`.
-/

namespace Games.FeigeKilian
section

open scoped BigOperators
open Classical
open PCP.DinurReingold

noncomputable section

/-- The simple graph obtained from an edge-indexed `TannerCode.RegularGraph`. -/
def regularGraphToSimpleGraph
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {D : ℕ} (G : TannerCode.RegularGraph V E D) : SimpleGraph V :=
  SimpleGraph.mk
    (fun u v => ∃ e, (G.fst e = u ∧ G.snd e = v) ∨
      (G.fst e = v ∧ G.snd e = u))
    (by
      constructor
      intro u v h
      rcases h with ⟨e, h | h⟩
      · exact ⟨e, Or.inr h⟩
      · exact ⟨e, Or.inl h⟩)
    (by
      constructor
      intro v h
      rcases h with ⟨e, h | h⟩
      · exact G.fst_ne_snd e (h.1.trans h.2.symm)
      · exact G.fst_ne_snd e (h.1.trans h.2.symm))

@[simp] theorem regularGraphToSimpleGraph_adj
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {D : ℕ} (G : TannerCode.RegularGraph V E D) (u v : V) :
    (regularGraphToSimpleGraph G).Adj u v ↔
      ∃ e, (G.fst e = u ∧ G.snd e = v) ∨
        (G.fst e = v ∧ G.snd e = u) := Iff.rfl

noncomputable instance regularGraphToSimpleGraph_decidableRel
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {D : ℕ} (G : TannerCode.RegularGraph V E D) :
    DecidableRel (regularGraphToSimpleGraph G).Adj := Classical.decRel _

/-- For a graph without parallel edges, the number of edges spanned by `Q` in
`regularGraphToSimpleGraph G` (the count `internalEdgeCount` used by Feige--Kilian) equals the
edge-indexed count used by the Tanner spectral bound. -/
theorem internalEdgeCount_eq_filter_card_of_no_parallel
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {D : ℕ} (G : TannerCode.RegularGraph V E D)
    (hparallel : ∀ e f,
      (G.fst e = G.fst f ∧ G.snd e = G.snd f) ∨
      (G.fst e = G.snd f ∧ G.snd e = G.fst f) → e = f)
    (Q : Finset V) :
    internalEdgeCount (regularGraphToSimpleGraph G) Q =
      (Finset.univ.filter (fun e : E =>
        G.fst e ∈ Q ∧ G.snd e ∈ Q)).card := by
  classical
  let H := regularGraphToSimpleGraph G
  let : DecidableRel H.Adj := Classical.decRel _
  let K : SimpleGraph Q := SimpleGraph.comap (fun v : Q => v.1) H
  let A := {e : E // G.fst e ∈ Q ∧ G.snd e ∈ Q}
  have h0 : ∀ p : A, K.Adj
      (⟨G.fst p.1, p.2.1⟩ : Q) (⟨G.snd p.1, p.2.2⟩ : Q) := by
    intro p
    change H.Adj (G.fst p.1) (G.snd p.1)
    exact (regularGraphToSimpleGraph_adj G _ _).2
      ⟨p.1, Or.inl ⟨rfl, rfl⟩⟩
  have h1 : ∀ p : A, K.Adj
      (⟨G.snd p.1, p.2.2⟩ : Q) (⟨G.fst p.1, p.2.1⟩ : Q) := by
    intro p
    change H.Adj (G.snd p.1) (G.fst p.1)
    exact (regularGraphToSimpleGraph_adj G _ _).2
      ⟨p.1, Or.inr ⟨rfl, rfl⟩⟩
  let f0 : A → K.Dart := fun p =>
    ⟨(⟨G.fst p.1, p.2.1⟩, ⟨G.snd p.1, p.2.2⟩), h0 p⟩
  let f1 : A → K.Dart := fun p =>
    ⟨(⟨G.snd p.1, p.2.2⟩, ⟨G.fst p.1, p.2.1⟩), h1 p⟩
  let f : A × Bool → K.Dart := fun z => if z.2 then f1 z.1 else f0 z.1
  have hf_inj : Function.Injective f := by
    intro z w hzw
    rcases z with ⟨ze, zb⟩
    rcases w with ⟨we, wb⟩
    by_cases hz : zb = true
    · by_cases hw : wb = true
      · simp only [f, hz, hw, ↓reduceIte, f1] at hzw
        have hfst : G.snd ze = G.snd we := congrArg
          (fun d : K.Dart => d.toProd.1.1) hzw
        have hsnd : G.fst ze = G.fst we := congrArg
          (fun d : K.Dart => d.toProd.2.1) hzw
        have hedge0 : (ze : E) = (we : E) :=
          hparallel ze we (Or.inl ⟨hsnd, hfst⟩)
        have hedge : ze = we := Subtype.ext hedge0
        subst we
        cases hz
        cases hw
        rfl
      · have hw' : wb = false := Bool.eq_false_of_not_eq_true hw
        simp only [f, hz, hw', ↓reduceIte, f0, f1] at hzw
        have hfst : G.snd ze = G.fst we := congrArg
          (fun d : K.Dart => d.toProd.1.1) hzw
        have hsnd : G.fst ze = G.snd we := congrArg
          (fun d : K.Dart => d.toProd.2.1) hzw
        have hedge0 : (ze : E) = (we : E) :=
          hparallel ze we (Or.inr ⟨hsnd, hfst⟩)
        have hedge : ze = we := Subtype.ext hedge0
        subst we
        exact False.elim (G.fst_ne_snd ze hsnd)
    · have hz' : zb = false := Bool.eq_false_of_not_eq_true hz
      by_cases hw : wb = true
      · simp only [f, hz', hw, ↓reduceIte, f0, f1] at hzw
        have hfst : G.fst ze = G.snd we := congrArg
          (fun d : K.Dart => d.toProd.1.1) hzw
        have hsnd : G.snd ze = G.fst we := congrArg
          (fun d : K.Dart => d.toProd.2.1) hzw
        have hedge0 : (ze : E) = (we : E) :=
          hparallel ze we (Or.inr ⟨hfst, hsnd⟩)
        have hedge : ze = we := Subtype.ext hedge0
        subst we
        exact False.elim (G.fst_ne_snd ze hfst)
      · have hw' : wb = false := Bool.eq_false_of_not_eq_true hw
        simp only [f, hz', hw', f0, f1] at hzw
        have hfst : G.fst ze = G.fst we := congrArg
          (fun d : K.Dart => d.toProd.1.1) hzw
        have hsnd : G.snd ze = G.snd we := congrArg
          (fun d : K.Dart => d.toProd.2.1) hzw
        have hedge0 : (ze : E) = (we : E) :=
          hparallel ze we (Or.inl ⟨hfst, hsnd⟩)
        have hedge : ze = we := Subtype.ext hedge0
        subst we
        cases hz'
        cases hw'
        rfl
  have hf_surj : Function.Surjective f := by
    intro z
    rcases z with ⟨p, hp⟩
    change H.Adj p.1.1 p.2.1 at hp
    obtain ⟨e, he⟩ := (regularGraphToSimpleGraph_adj G _ _).1 hp
    rcases he with he | he
    · let a : A := ⟨e, he.1.symm ▸ p.1.2, he.2.symm ▸ p.2.2⟩
      refine ⟨(a, false), ?_⟩
      simp only [f, Bool.false_eq_true, ↓reduceIte, f0]
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · apply Subtype.ext
        simpa [a] using he.1
      · apply Subtype.ext
        simpa [a] using he.2
    · let a : A := ⟨e, he.1.symm ▸ p.2.2, he.2.symm ▸ p.1.2⟩
      refine ⟨(a, true), ?_⟩
      simp only [f, ↓reduceIte, f1]
      apply SimpleGraph.Dart.ext
      apply Prod.ext
      · apply Subtype.ext
        simpa [a] using he.2
      · apply Subtype.ext
        simpa [a] using he.1
  have hcard : Fintype.card (A × Bool) = Fintype.card K.Dart :=
    Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  have hA : Fintype.card A =
      (Finset.univ.filter (fun e : E =>
        G.fst e ∈ Q ∧ G.snd e ∈ Q)).card := by
    rw [Fintype.card_subtype]
  have hcardA : Fintype.card (A × Bool) =
      2 * (Finset.univ.filter (fun e : E =>
        G.fst e ∈ Q ∧ G.snd e ∈ Q)).card := by
    rw [Fintype.card_prod, Fintype.card_bool, hA]
    omega
  have hdart := SimpleGraph.dart_card_eq_twice_card_edges K
  change K.edgeFinset.card =
    (Finset.univ.filter (fun e : E =>
      G.fst e ∈ Q ∧ G.snd e ∈ Q)).card
  have hEq : 2 * K.edgeFinset.card =
      2 * (Finset.univ.filter (fun e : E =>
        G.fst e ∈ Q ∧ G.snd e ∈ Q)).card := by
    omega
  omega

/-- A `D`-regular edge-indexed graph without parallel edges gives a `D`-regular simple graph.  The
map sending an incident edge to its other endpoint is injective because there are no parallel
edges, and it is onto the neighbor set by the definition of adjacency. -/
theorem regularGraphToSimpleGraph_isRegularOfDegree_of_no_parallel
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {D : ℕ} (G : TannerCode.RegularGraph V E D)
    (hparallel : ∀ e f,
      (G.fst e = G.fst f ∧ G.snd e = G.snd f) ∨
      (G.fst e = G.snd f ∧ G.snd e = G.fst f) → e = f) :
    (regularGraphToSimpleGraph G).IsRegularOfDegree D := by
  classical
  let H := regularGraphToSimpleGraph G
  let : DecidableRel H.Adj := Classical.decRel _
  intro v
  let I := {e : E // G.fst e = v ∨ G.snd e = v}
  let other : I → V := fun e =>
    if G.fst e.1 = v then G.snd e.1 else G.fst e.1
  have hother_mem : ∀ e : I, other e ∈ H.neighborFinset v := by
    intro e
    apply (H.mem_neighborFinset v (other e)).2
    dsimp [other]
    by_cases h : G.fst e.1 = v
    · rw [ite_eq_left h]
      exact (regularGraphToSimpleGraph_adj G _ _).2
        ⟨e.1, Or.inl ⟨h, rfl⟩⟩
    · rw [ite_eq_right h]
      rcases e.2 with h' | h'
      · exact (h h').elim
      · exact (regularGraphToSimpleGraph_adj G _ _).2
          ⟨e.1, Or.inr ⟨rfl, h'⟩⟩
  have hother_inj : ∀ e f : I, other e = other f → e = f := by
    intro e f h
    by_cases he : G.fst e.1 = v
    · by_cases hf : G.fst f.1 = v
      · have hsf : G.snd e.1 = G.snd f.1 := by
          simpa [other, he, hf] using h
        have hef0 : (e.1 : E) = (f.1 : E) :=
          hparallel e.1 f.1 (Or.inl ⟨he.trans hf.symm, hsf⟩)
        exact Subtype.ext hef0
      · rcases f.2 with hf' | hf'
        · exact (hf hf').elim
        · have hsf : G.snd e.1 = G.fst f.1 := by
            simpa [other, he, hf] using h
          have hef0 : (e.1 : E) = (f.1 : E) :=
            hparallel e.1 f.1 (Or.inr ⟨he.trans hf'.symm, hsf⟩)
          exact Subtype.ext hef0
    · rcases e.2 with he' | he'
      · exact (he he').elim
      · by_cases hf : G.fst f.1 = v
        · have hsf : G.fst e.1 = G.snd f.1 := by
            simpa [other, he, hf] using h
          have hef0 : (e.1 : E) = (f.1 : E) :=
            hparallel e.1 f.1 (Or.inr ⟨hsf, he'.trans hf.symm⟩)
          exact Subtype.ext hef0
        · rcases f.2 with hf' | hf'
          · exact (hf hf').elim
          · have hsf : G.fst e.1 = G.fst f.1 := by
              simpa [other, he, hf] using h
            have hef0 : (e.1 : E) = (f.1 : E) :=
              hparallel e.1 f.1 (Or.inl ⟨hsf, he'.trans hf'.symm⟩)
            exact Subtype.ext hef0
  have hother_surj : ∀ w, w ∈ H.neighborFinset v → ∃ e : I, other e = w := by
    intro w hw
    have hadj : H.Adj v w := (H.mem_neighborFinset v w).1 hw
    obtain ⟨e, he⟩ := (regularGraphToSimpleGraph_adj G _ _).1 hadj
    rcases he with he | he
    · let e' : I := ⟨e, Or.inl he.1⟩
      refine ⟨e', ?_⟩
      change (if G.fst e = v then G.snd e else G.fst e) = w
      rw [ite_eq_left he.1]
      exact he.2
    · let e' : I := ⟨e, Or.inr he.2⟩
      have hne : ¬ G.fst e = v := by
        intro h'
        apply G.fst_ne_snd e
        exact h'.trans he.2.symm
      refine ⟨e', ?_⟩
      change (if G.fst e = v then G.snd e else G.fst e) = w
      rw [ite_eq_right hne]
      exact he.1
  have hcard :
      (Finset.univ : Finset I).card = (H.neighborFinset v).card := by
    refine Finset.card_bij (fun e _ => other e) ?_ ?_ ?_
    · intro e _
      exact hother_mem e
    · intro e _ f _ h
      exact hother_inj e f h
    · intro w hw
      obtain ⟨e, he⟩ := hother_surj w hw
      exact ⟨e, Finset.mem_univ _, he⟩
  have hI : (Finset.univ : Finset I).card = D := by
    rw [Finset.card_univ]
    have h := Fintype.card_congr (G.incident v)
    simpa using h.symm
  change H.degree v = D
  calc
    H.degree v = (H.neighborFinset v).card :=
      (H.card_neighborFinset_eq_degree v).symm
    _ = (Finset.univ : Finset I).card := hcard.symm
    _ = D := hI

/-- In the MGG lift, every vertex set `U` with `8 |U| ≤ |V|` spans at most `29 |U| / 8` edges.

The spectral inequality is applied before any absolute value or square is introduced.  With
`α = |U|/|V|` it bounds the edges spanned by `U` by

`8 |U| α + (5 sqrt 2 / 8) 8 |U| (1 - α)`.

The cutoff `8 |U| ≤ |V|` gives `α ≤ 1/8`, and the estimate `5 sqrt 2 / 8 ≤ 25/28` then makes four
times this expression at most `29 |U|`. -/
theorem mgg_induced_edge_count_le_29
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (U : Finset (MGGLift.LVtx m))
    (hU : 8 * U.card ≤ Fintype.card (MGGLift.LVtx m)) :
    8 * internalEdgeCount
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))) U ≤
      29 * U.card := by
  let G := MGGLift.liftGraph (m := m)
  let H := regularGraphToSimpleGraph G
  have hprofile :
      2 * ((Finset.univ.filter (fun e =>
        G.fst e ∈ U ∧ G.snd e ∈ U)).card : ℝ) ≤
        (8 : ℝ) * U.card ^ 2 / Fintype.card (MGGLift.LVtx m) +
          (CodeAssembly.mggTheta * 8) * U.card *
            (1 - (U.card : ℝ) / Fintype.card (MGGLift.LVtx m)) := by
    obtain ⟨W⟩ := CodeAssembly.nonempty_spectralWitness_liftGraph m
    simpa [G] using TannerCode.inducedEdgeCount_le G W U
  have hbridge := internalEdgeCount_eq_filter_card_of_no_parallel G
    (fun e f h => by
      simpa only [MGGLift.liftGraph_fst, MGGLift.liftGraph_snd] using
        MGGLift.liftGraph_no_parallel hm e f h) U
  have hsqrt : Real.sqrt 2 ≤ (10 : ℝ) / 7 := by
    have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by
      rw [Real.sq_sqrt]
      norm_num
    have hnonneg : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have htheta : CodeAssembly.mggTheta ≤ (25 : ℝ) / 28 := by
    unfold CodeAssembly.mggTheta
    nlinarith [hsqrt]
  have htheta_nonneg : 0 ≤ CodeAssembly.mggTheta :=
    CodeAssembly.mggTheta_nonneg
  have hn : (0 : ℝ) < Fintype.card (MGGLift.LVtx m) := by
    rw [MGGLift.card_LVtx]
    have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have hratio :
      (U.card : ℝ) / Fintype.card (MGGLift.LVtx m) ≤ (1 : ℝ) / 8 := by
    apply (div_le_iff₀ hn).2
    have hU' : (8 : ℝ) * U.card ≤ Fintype.card (MGGLift.LVtx m) := by
      exact_mod_cast hU
    nlinarith
  let a : ℝ := (U.card : ℝ) / Fintype.card (MGGLift.LVtx m)
  have ha : a ≤ (1 : ℝ) / 8 := hratio
  have hcoef : 0 ≤ 1 - CodeAssembly.mggTheta := by
    nlinarith [htheta]
  have hmix :
      a + CodeAssembly.mggTheta * (1 - a) ≤ (29 : ℝ) / 32 := by
    have hmul := mul_le_mul_of_nonneg_right ha hcoef
    nlinarith [hmul, htheta]
  have hprofile' :
      2 * ((Finset.univ.filter (fun e =>
        G.fst e ∈ U ∧ G.snd e ∈ U)).card : ℝ) ≤
        8 * (U.card : ℝ) * a +
          (CodeAssembly.mggTheta * 8) * (U.card : ℝ) * (1 - a) := by
    convert hprofile using 1
    simp [a]
    ring
  have hR :
      4 * (8 * (U.card : ℝ) * a +
          (CodeAssembly.mggTheta * 8) * (U.card : ℝ) * (1 - a)) ≤
        29 * (U.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hmix
      (by positivity : 0 ≤ (32 : ℝ) * U.card)
    nlinarith [hmul]
  have hreal :
      8 * (internalEdgeCount H U : ℝ) ≤ 29 * (U.card : ℝ) := by
    rw [hbridge]
    have hmul := mul_le_mul_of_nonneg_left hprofile' (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith [hmul, hR]
  have hnat : 8 * internalEdgeCount H U ≤ 29 * U.card := by
    exact_mod_cast hreal
  simpa [H, G] using hnat

/-- Small-set expansion of the MGG lift in the form `edgeExpansionAtLeast` with degree `8` and
slack `29`, for every vertex set `U` with `8 |U| ≤ |V|`. -/
theorem mgg_edge_expansion_at_least_29
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (U : Finset (MGGLift.LVtx m))
    (hU : 8 * U.card ≤ Fintype.card (MGGLift.LVtx m)) :
    edgeExpansionAtLeast
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))) 8 29 U := by
  let G := MGGLift.liftGraph (m := m)
  let H := regularGraphToSimpleGraph G
  have hreg : H.IsRegularOfDegree 8 := by
    apply regularGraphToSimpleGraph_isRegularOfDegree_of_no_parallel G
    intro e f h
    simpa only [MGGLift.liftGraph_fst, MGGLift.liftGraph_snd] using
      MGGLift.liftGraph_no_parallel hm e f h
  have hbound := mgg_induced_edge_count_le_29 m hm U hU
  have hresult : edgeExpansionAtLeast H 8 29 U :=
    (edgeExpansionAtLeast_iff_internalEdgeCount_le H 8 29 U hreg).2 hbound
  simpa [H, G] using hresult

/-- `mgg_edge_expansion_at_least_29` with the cutoff written `|U| ≤ |V| / 8`, the form used in
Lemma 15. -/
theorem mgg_edge_expansion_at_least_29_of_div
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (U : Finset (MGGLift.LVtx m))
    (hU : U.card ≤ Fintype.card (MGGLift.LVtx m) / 8) :
    edgeExpansionAtLeast
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))) 8 29 U := by
  have hU' : 8 * U.card ≤ Fintype.card (MGGLift.LVtx m) := by
    have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mp hU
    omega
  exact mgg_edge_expansion_at_least_29 m hm U hU'

/-- Lemma 15 for the MGG lift: if `0 < t` and `8^2 t < |V|`, the orientation game with answer bound
`29` satisfies `YSoftExtension` with parameter `t`.  The vertex type has no canonical order, so the
proof uses the order transported from `Fin |V|`. -/
theorem mgg_orientation_game_y_soft_of_degree_sq
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (t : ℕ) (ht : 0 < t)
    (hdegree : 8 ^ 2 * t < Fintype.card (MGGLift.LVtx m)) :
    YSoftExtension
      (orientationGameSupport
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))))
      (orientationPairAccept
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))) 29) t := by
  let G := MGGLift.liftGraph (m := m)
  let H := regularGraphToSimpleGraph G
  let eV : MGGLift.LVtx m ≃ Fin (Fintype.card (MGGLift.LVtx m)) :=
    Fintype.equivFin _
  let : LinearOrder (MGGLift.LVtx m) := LinearOrder.lift' eV eV.injective
  let v : MGGLift.LVtx m :=
    Classical.choice (inferInstance : Nonempty (MGGLift.LVtx m))
  let e : MGGLift.LVtx m × Fin 4 := (G.incident v 0).1
  have he : H.Adj (G.fst e) (G.snd e) := by
    exact (regularGraphToSimpleGraph_adj G _ _).2
      ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  let : Nonempty H.Dart := ⟨⟨(G.fst e, G.snd e), he⟩⟩
  have hreg : H.IsRegularOfDegree 8 := by
    apply regularGraphToSimpleGraph_isRegularOfDegree_of_no_parallel G
    intro e f h
    simpa only [MGGLift.liftGraph_fst, MGGLift.liftGraph_snd] using
      MGGLift.liftGraph_no_parallel hm e f h
  have hexpand : ∀ Q : Finset (MGGLift.LVtx m),
      Q.card ≤ Fintype.card (MGGLift.LVtx m) / 8 →
        edgeExpansionAtLeast H 8 29 Q := by
    intro Q hQ
    exact mgg_edge_expansion_at_least_29_of_div m hm Q hQ
  have hresult := feigeKilian_orientation_game_y_soft_of_degree_sq
    H (Fintype.card (MGGLift.LVtx m)) 8 t 29 rfl hreg (by norm_num) (by norm_num)
      ht hdegree hexpand
  simpa [H, G] using hresult

/-- The MGG lift has a dart.  The game-level statements use this to install the same local
`Nonempty H.Dart` instance as Lemma 15. -/
theorem mgg_orientation_dart_nonempty
    (m : ℕ) [NeZero m] :
    Nonempty
      (regularGraphToSimpleGraph
        (MGGLift.liftGraph (m := m))).Dart := by
  let G := MGGLift.liftGraph (m := m)
  let H := regularGraphToSimpleGraph G
  let v : MGGLift.LVtx m :=
    Classical.choice (inferInstance : Nonempty (MGGLift.LVtx m))
  let e : MGGLift.LVtx m × Fin 4 := (G.incident v 0).1
  have he : H.Adj (G.fst e) (G.snd e) := by
    exact (regularGraphToSimpleGraph_adj G _ _).2
      ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  simpa [H, G] using
    (show Nonempty H.Dart from ⟨⟨(G.fst e, G.snd e), he⟩⟩)

/-- The 8-regular MGG lift has `8 * (5 * m^2) = 40 * m^2` darts. -/
theorem mgg_orientation_dart_card
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    Fintype.card
        (regularGraphToSimpleGraph
          (MGGLift.liftGraph (m := m))).Dart =
      40 * m ^ 2 := by
  let G := MGGLift.liftGraph (m := m)
  let H := regularGraphToSimpleGraph G
  have hreg : H.IsRegularOfDegree 8 := by
    apply regularGraphToSimpleGraph_isRegularOfDegree_of_no_parallel G
    intro e f h
    simpa only [MGGLift.liftGraph_fst, MGGLift.liftGraph_snd] using
      MGGLift.liftGraph_no_parallel hm e f h
  have hcardDart : Fintype.card H.Dart = 8 * Fintype.card (MGGLift.LVtx m) := by
    rw [H.dart_card_eq_sum_degrees]
    simp_rw [hreg.degree_eq]
    simp [mul_comm]
  simpa [H, G, hcardDart, MGGLift.card_LVtx] using
    (show 8 * Fintype.card (MGGLift.LVtx m) = 40 * m ^ 2 by
      rw [MGGLift.card_LVtx]
      ring)

/-- The MGG lift has `5 * m^2` vertices, so the hypothesis `8^2 t < |V|` of
`mgg_orientation_game_y_soft_of_degree_sq` holds with `t = m` once `m ≥ 13`: the orientation game
is `Y`-soft with parameter `m`. -/
theorem mgg_orientation_game_y_soft_of_linear_budget
    (m : ℕ) [NeZero m] (hm : 13 ≤ m) :
    YSoftExtension
      (orientationGameSupport
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))))
      (orientationPairAccept
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))) 29) m := by
  apply mgg_orientation_game_y_soft_of_degree_sq m (by omega) m (by omega)
  rw [MGGLift.card_LVtx]
  nlinarith

/-- The `Y`-softness of the digitized orientation game of Section 5.3 on the MGG lift, for arbitrary
digit codes, when `h ≤ ell`, `0 < t` and `8^2 t < |V|`: an orientation answer converts into digit
lists whose accepted darts satisfy the same softness bound. -/
theorem mgg_digit_orientation_y_soft_of_degree_sq
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (q ell h t : ℕ) (hhalf : h ≤ ell)
    (codeLeft codeRight :
      (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))).Dart →
        Fin ell → Fin q)
    (ht : 0 < t)
    (hdegree : 8 ^ 2 * t < Fintype.card (MGGLift.LVtx m)) :
    YSoftExtension
      (orientationGameSupport
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))))
      (digitOrientationPairAccept
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m)))
        q ell h 29 codeLeft codeRight) t := by
  let G := MGGLift.liftGraph (m := m)
  let H := regularGraphToSimpleGraph G
  let v : MGGLift.LVtx m :=
    Classical.choice (inferInstance : Nonempty (MGGLift.LVtx m))
  let e : MGGLift.LVtx m × Fin 4 := (G.incident v 0).1
  have he : H.Adj (G.fst e) (G.snd e) := by
    exact (regularGraphToSimpleGraph_adj G _ _).2
      ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  let : Nonempty H.Dart := ⟨⟨(G.fst e, G.snd e), he⟩⟩
  have hysoft := mgg_orientation_game_y_soft_of_degree_sq m hm t ht hdegree
  have hresult :=
    feigeKilian_digit_orientation_y_soft_of_orientation
      H q ell h 29 t hhalf codeLeft codeRight hysoft
  simpa [H, G] using hresult

/-- `mgg_digit_orientation_y_soft_of_degree_sq` with `t = m`, for `m ≥ 13` and arbitrary digit
codes. -/
theorem mgg_digit_orientation_y_soft_of_linear_budget
    (m : ℕ) [NeZero m] (hm : 13 ≤ m) (q ell h : ℕ) (hhalf : h ≤ ell)
    (codeLeft codeRight :
      (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))).Dart →
        Fin ell → Fin q) :
    YSoftExtension
      (orientationGameSupport
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m))))
      (digitOrientationPairAccept
        (regularGraphToSimpleGraph (MGGLift.liftGraph (m := m)))
        q ell h 29 codeLeft codeRight) m := by
  let G := MGGLift.liftGraph (m := m)
  let H := regularGraphToSimpleGraph G
  let v : MGGLift.LVtx m :=
    Classical.choice (inferInstance : Nonempty (MGGLift.LVtx m))
  let e : MGGLift.LVtx m × Fin 4 := (G.incident v 0).1
  have he : H.Adj (G.fst e) (G.snd e) := by
    exact (regularGraphToSimpleGraph_adj G _ _).2
      ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  let : Nonempty H.Dart := ⟨⟨(G.fst e, G.snd e), he⟩⟩
  have hysoft := mgg_orientation_game_y_soft_of_linear_budget m hm
  have hresult :=
    feigeKilian_digit_orientation_y_soft_of_orientation
      H q ell h 29 m hhalf codeLeft codeRight hysoft
  simpa [H, G] using hresult

end
end
end Games.FeigeKilian
