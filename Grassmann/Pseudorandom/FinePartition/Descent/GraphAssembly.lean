import Grassmann.Pseudorandom.FinePartition.Descent.PeelStep

/-!
# Lemma A.3: graph / pure-`Q` basis and `finrank` descent

Two ingredients of the proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006, Appendix A), for a subspace `W ≤ P × Q`:

* `exists_graphPureQBasis`: `W` has a basis consisting of graph vectors `p_i + σ_i(q)` lifting a
  basis of the projection `fst(W)`, together with a basis of the pure-`Q` part `W ∩ ({0} ⊕ Q)`;
* `residual_finrank_lt`: splitting off a nonzero summand strictly lowers `finrank`, which makes
  the iteration in the proof of Lemma A.3 well founded.

Lemma A.3 produces the families A₈ … A₁₁ of the basis (19) of `rowspan(M₄)` (§5.4).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

/-!
## The graph / pure-`Q` split

The proof of Lemma A.3 iterates the direct-sum step `step_isInternalDirectSum`.  Taken with
`S = ⊥`, that step is the split

  `W = Span{p_i + σ_i(q)} ⊕ (W ∩ ({0} ⊕ Q))`

where `{p_i}` is a basis of the projection `W_P = fst(W)` lifted into `W` (graph vectors of the
shape of A₈ = `{p_i + σ(q) : i ∈ Δ₁}` and of A₁₀ = `C₁`) and `W ∩ ({0} ⊕ Q)` is the pure-`Q`
remainder (the shape of the A₁₁ vectors `q_j ∈ C₂`).  This section turns that split into a
`Module.Basis` of `W`.

The normal forms with explicit `σ`-graph shapes built on it are `exists_normalFormBasis` and
`exists_fineBlockNormalForm` in `Grassmann.Pseudorandom.FinePartition.NormalForm`.
-/

section LemmaA3Assembly

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The pure-`Q` part of `W`: the vectors of `W` whose first coordinate is `0`. -/
def pureQ (Wfull : Submodule K (P × Q)) : Submodule K (P × Q) :=
  Wfull ⊓ ((⊥ : Submodule K P).prod (⊤ : Submodule K Q))

/--
Every element of the first-coordinate projection `W_P = fst(W)` lifts to a
member of `W` with that first coordinate.  This produces the `Δ₁` graph
vectors `p_i + σ_i(q) ∈ W` from a basis `{p_i}` of `W_P`.
-/
theorem exists_graphLift
    (Wfull : Submodule K (P × Q)) {x : P}
    (hx : x ∈ Wfull.map (LinearMap.fst K P Q)) :
    ∃ g ∈ Wfull, g.1 = x := by
  rcases hx with ⟨g, hg, hg1⟩
  exact ⟨g, hg, hg1⟩

/--
A chosen graph-lift family for a vector family `p : ι → P` whose values all lie
in `W_P = fst(W)`.  `gv i ∈ W` and `(gv i).1 = p i`.
-/
theorem exists_graphLiftFamily
    {ι : Type x} (Wfull : Submodule K (P × Q)) (p : ι → P)
    (hp : ∀ i, p i ∈ Wfull.map (LinearMap.fst K P Q)) :
    ∃ gv : ι → P × Q, (∀ i, gv i ∈ Wfull) ∧ (∀ i, (gv i).1 = p i) := by
  choose gv hgvW hgv1 using fun i => exists_graphLift Wfull (hp i)
  exact ⟨gv, hgvW, hgv1⟩

/-- Mirror of `exists_graphLift` for the second coordinate: every
element of `W_Q = snd(W)` lifts to a member of `W` with that second coordinate. -/
theorem exists_graphLiftSnd
    (Wfull : Submodule K (P × Q)) {y : Q}
    (hy : y ∈ Wfull.map (LinearMap.snd K P Q)) :
    ∃ g ∈ Wfull, g.2 = y := by
  rcases hy with ⟨g, hg, hg2⟩
  exact ⟨g, hg, hg2⟩

/-- Mirror of `exists_graphLiftFamily` for the second coordinate. -/
theorem exists_graphLiftFamilySnd
    {ι : Type x} (Wfull : Submodule K (P × Q)) (q : ι → Q)
    (hq : ∀ i, q i ∈ Wfull.map (LinearMap.snd K P Q)) :
    ∃ gv : ι → P × Q, (∀ i, gv i ∈ Wfull) ∧ (∀ i, (gv i).2 = q i) := by
  choose gv hgvW hgv2 using fun i => exists_graphLiftSnd Wfull (hq i)
  exact ⟨gv, hgvW, hgv2⟩

/--
With `gv` a graph-lift of an independent first-coordinate family `p`, the span
of `gv` is internally complemented in `W` by the pure-`Q` part:
`W = Span(gv) ⊕ (W ∩ ({0} ⊕ Q))`.  This is the single iteration step taken with
`S = ⊥`.
-/
theorem graph_pureQ_isInternalDirectSum
    {ι : Type x} (Wfull : Submodule K (P × Q)) (gv : ι → P × Q)
    (hgvW : ∀ k, gv k ∈ Wfull)
    (hp_li : LinearIndependent K (fun k => (gv k).1))
    (hcover : ∀ w ∈ Wfull,
      (w.1) ∈ Submodule.span K (Set.range (fun k => (gv k).1))) :
    Disjoint (Submodule.span K (Set.range gv)) (pureQ Wfull) ∧
      Submodule.span K (Set.range gv) ⊔ pureQ Wfull = Wfull := by
  have hstep :=
    step_isInternalDirectSum (⊥ : Submodule K P) Wfull gv hgvW hp_li
      (disjoint_bot_right :
        Disjoint (Submodule.span K (Set.range (fun k => (gv k).1)))
          (⊥ : Submodule K P))
      (by
        intro w hw
        simpa using hcover w hw)
  simpa [pureQ] using hstep

/--
Independence of the matched family `Sum.elim gv c` where `gv` are the graph
vectors (independent fresh first coordinates) and `c` is any independent family
inside the pure-`Q` part `W ∩ ({0} ⊕ Q)`.
-/
theorem graph_pureQ_sumElim_linearIndependent
    {ι : Type x} {κ : Type y} (Wfull : Submodule K (P × Q))
    (gv : ι → P × Q) (c : κ → P × Q)
    (hgvW : ∀ k, gv k ∈ Wfull)
    (hp_li : LinearIndependent K (fun k => (gv k).1))
    (hcover : ∀ w ∈ Wfull,
      (w.1) ∈ Submodule.span K (Set.range (fun k => (gv k).1)))
    (hc_li : LinearIndependent K c)
    (hc_le : Submodule.span K (Set.range c) ≤ pureQ Wfull) :
    LinearIndependent K (Sum.elim gv c) := by
  have hgv_li : LinearIndependent K gv :=
    LinearIndependent.of_comp (LinearMap.fst K P Q)
      (by
        have hfun : (LinearMap.fst K P Q) ∘ gv = fun k => (gv k).1 := by funext k; rfl
        rw [hfun]; exact hp_li)
  have hdis :=
    (graph_pureQ_isInternalDirectSum Wfull gv hgvW hp_li hcover).1
  exact LinearIndependent.sum_type hgv_li hc_li (hdis.mono_right hc_le)

/--
**Graph / pure-`Q` basis of `W`.**
There are vectors `gv i ∈ W` whose first coordinates form a basis of the projection
`W_P = fst(W)`, and vectors `c j` spanning the pure-`Q` part `W ∩ ({0} ⊕ Q)`, such that
`Sum.elim gv c` is a basis of `W`.  The `gv` have the shape `p_i + σ_i(q)` of the A₈ and A₁₀
vectors of Lemma A.3, and the `c` the shape `q_j` of the A₁₁ vectors; together they realise the
split `W = Span{p_i + σ_i(q)} ⊕ (W ∩ ({0} ⊕ Q))`.
-/
theorem exists_graphPureQBasis
    (Wfull : Submodule K (P × Q)) :
    ∃ (ι : Type v) (κ : Type (max v w)) (gv : ι → P × Q) (c : κ → P × Q),
      (∀ i, gv i ∈ Wfull) ∧
      (∀ j, c j ∈ pureQ Wfull) ∧
      LinearIndependent K (fun i => (gv i).1) ∧
      Submodule.span K (Set.range (fun i => (gv i).1)) = Wfull.map (LinearMap.fst K P Q) ∧
      Submodule.span K (Set.range c) = pureQ Wfull ∧
      ∃ _basis : Basis (ι ⊕ κ) K Wfull,
        ∀ s, ((_basis s : Wfull) : P × Q) = Sum.elim gv c s := by
  classical
  -- Basis of the projection `W_P`, lifted into `P`.
  set WP : Submodule K P := Wfull.map (LinearMap.fst K P Q) with hWP
  let pB := Basis.ofVectorSpace K WP
  set p : Basis.ofVectorSpaceIndex K WP → P := fun i => ((pB i : WP) : P) with hp_def
  have hpWP : ∀ i, p i ∈ WP := fun i => (pB i).2
  have hp_li : LinearIndependent K p :=
    (pB.linearIndependent).map' WP.subtype (by simp)
  have hp_span : Submodule.span K (Set.range p) = WP := by
    have hcomp : (Set.range p) = WP.subtype '' (Set.range pB) := by
      rw [hp_def, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, pB.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- Graph-lift the projection basis into `W`.
  obtain ⟨gv, hgvW, hgv1⟩ :=
    exists_graphLiftFamily Wfull p (by simpa [hWP] using hpWP)
  have hgvfst_li : LinearIndependent K (fun k => (gv k).1) := by
    have hfun : (fun k => (gv k).1) = p := by funext k; exact hgv1 k
    rw [hfun]; exact hp_li
  have hgvfst_span :
      Submodule.span K (Set.range (fun k => (gv k).1)) = WP := by
    have hfun : (fun k => (gv k).1) = p := by funext k; exact hgv1 k
    rw [hfun]; exact hp_span
  -- The covering hypothesis: every `w.1 ∈ W_P = Span(fst gv)`.
  have hcover : ∀ w ∈ Wfull,
      (w.1) ∈ Submodule.span K (Set.range (fun k => (gv k).1)) := by
    intro w hw
    rw [hgvfst_span, hWP]
    exact ⟨w, hw, rfl⟩
  -- Basis of the pure-`Q` part, lifted into `P × Q`.
  set PQ : Submodule K (P × Q) := pureQ Wfull with hPQ
  let cB0 := Basis.ofVectorSpace K PQ
  set c : Basis.ofVectorSpaceIndex K PQ → P × Q := fun j => ((cB0 j : PQ) : P × Q)
    with hc_def
  have hcPQ : ∀ j, c j ∈ PQ := fun j => (cB0 j).2
  have hc_li : LinearIndependent K c :=
    (cB0.linearIndependent).map' PQ.subtype (by simp)
  have hc_span : Submodule.span K (Set.range c) = PQ := by
    have hcomp : (Set.range c) = PQ.subtype '' (Set.range cB0) := by
      rw [hc_def, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, cB0.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- The matched family is independent and spans `W`.
  have hsum_li : LinearIndependent K (Sum.elim gv c) :=
    graph_pureQ_sumElim_linearIndependent Wfull gv c hgvW hgvfst_li hcover
      hc_li (by rw [hc_span])
  have hsum_span : Submodule.span K (Set.range (Sum.elim gv c)) = Wfull := by
    rw [Set.Sum.elim_range, Submodule.span_union]
    rw [show Submodule.span K (Set.range c) = PQ from hc_span]
    have hjoin :=
      (graph_pureQ_isInternalDirectSum Wfull gv hgvW hgvfst_li hcover).2
    simpa [hPQ] using hjoin
  -- Lift the matched family into the subtype `Wfull` and read off a basis.
  have hmemW : ∀ s, Sum.elim gv c s ∈ Wfull := by
    intro s
    have : Sum.elim gv c s ∈ Submodule.span K (Set.range (Sum.elim gv c)) :=
      Submodule.subset_span ⟨s, rfl⟩
    rwa [hsum_span] at this
  set famW : _ → Wfull := fun s => ⟨Sum.elim gv c s, hmemW s⟩ with hfamW_def
  have hfamW_li : LinearIndependent K famW := by
    apply LinearIndependent.of_comp Wfull.subtype
    have hcomp : Wfull.subtype ∘ famW = Sum.elim gv c := by funext s; rfl
    rw [hcomp]; exact hsum_li
  have hfamW_span : Submodule.span K (Set.range famW) = ⊤ := by
    apply Submodule.map_injective_of_injective Wfull.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have hrange : Wfull.subtype '' (Set.range famW) = Set.range (Sum.elim gv c) := by
      rw [← Set.range_comp]; rfl
    rw [hrange, hsum_span]
  refine ⟨Basis.ofVectorSpaceIndex K WP, Basis.ofVectorSpaceIndex K PQ, gv, c,
    hgvW, (by simpa [hPQ] using hcPQ), hgvfst_li, (by rw [hgvfst_span, hWP]),
    (by rw [hc_span, hPQ]), Basis.mk hfamW_li (by rw [hfamW_span]), ?_⟩
  intro s
  rw [Basis.mk_apply]

end LemmaA3Assembly

/-!
## `finrank` descent for the iteration of Lemma A.3

The proof of Lemma A.3 is an iterative descent: each peel step
(`step_isInternalDirectSum`) writes `W = Span(block) ⊕ W'` with a nonempty graph block, so `W'`
is strictly smaller, and the recursion terminates by `finrank` descent.  This section proves that
strict descent.
-/

section LemmaA3Finrank

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

open Module

/--
If `Wfull = Span(block) ⊕ W'` is an internal direct sum (disjoint summands whose
join is `Wfull`) and the `block` summand has positive dimension, then the
residual `W'` is strictly smaller than `Wfull`.  This is the descent measure for
the iteration in the proof of Lemma A.3.
-/
theorem residual_finrank_lt
    [FiniteDimensional K (P × Q)]
    (Wfull W' B : Submodule K (P × Q))
    (hdis : Disjoint B W') (hjoin : B ⊔ W' = Wfull)
    (hBpos : 0 < finrank K B) :
    finrank K W' < finrank K Wfull := by
  have hadd : finrank K B + finrank K W' = finrank K Wfull := by
    have := Submodule.finrank_sup_add_finrank_inf_eq B W'
    rw [hjoin, hdis.eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  omega

end LemmaA3Finrank

end FinePartition
end Grassmann.Pseudorandom
