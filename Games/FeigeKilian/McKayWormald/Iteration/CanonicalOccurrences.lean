import Games.FeigeKilian.McKayWormald.Iteration.Mixed

/-!
# McKay--Wormald: canonical edge occurrences of a multigraph

The iterated switching bounds (`mckayWormaldGraphClass_add_mixedEdgeChain_ratio_ge_lemma35` and
`mckayWormaldGraphClass_add_mixedEdgeChain_ratio_le`) add a multigraph `J` one unit edge at a
time, along an ordered list of edge occurrences. This file constructs such a list canonically
from the multiplicity function of `J`: each loop `ii` appears `μ_J(ii)` times and each non-loop
cell `{u, v}` with `u < v` appears `μ_J(uv)` times. The main result,
`mckayWormaldEdgeFold_canonical_eq_add`, says that adding the occurrences of this list to `H` one
by one produces `H + J`. The regrouping of the resulting products into McKay's
falling-factorial and `2 ^ (λ(J) + e(J))` factors is done in the companion files
`Iteration.DegreeRegrouping`, `Iteration.EdgeCountRegrouping` and
`Iteration.MultiplicityRegrouping`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- Raw edge occurrences on `Fin n`: a loop vertex `i`, or an ordered pair `(u, v)` with `u < v`.
This is `mckayWormaldPrescribedEdge n` with the non-loop summand written out as a subtype, which
keeps finite sums over it transparent. -/
def mckayWormaldPrescribedEdgeRaw (n : ℕ) :=
  Sum (Fin n) {uv : Fin n × Fin n // uv.1 < uv.2}

/-- The raw occurrence of the loop at `i`. -/
def mckayWormaldRawLoopOccurrence {n : ℕ} (i : Fin n) :
    mckayWormaldPrescribedEdgeRaw n :=
  Sum.inl i

/-- The raw occurrence of the non-loop cell `{u, v}`, given as `(u, v)` with `u < v`. -/
def mckayWormaldRawNonloopOccurrence {n : ℕ}
    (e : {uv : Fin n × Fin n // uv.1 < uv.2}) :
    mckayWormaldPrescribedEdgeRaw n :=
  Sum.inr e

/-- The canonical occurrence list of `J`: every loop `ii` repeated `μ_J(ii)` times, followed by
every non-loop cell `uv` (`u < v`) repeated `μ_J(uv)` times. -/
def mckayWormaldCanonicalRawEdgeList {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :
    List (mckayWormaldPrescribedEdgeRaw n) :=
  (Finset.univ.toList.flatMap fun i =>
    List.replicate (J.multiplicity i i) (mckayWormaldRawLoopOccurrence i)) ++
  (Finset.univ.toList.flatMap fun e : {uv : Fin n × Fin n // uv.1 < uv.2} =>
    List.replicate (J.multiplicity e.1.1 e.1.2)
      (mckayWormaldRawNonloopOccurrence e))

/-- The one-edge multigraph of a raw occurrence (a single loop or a single edge `uv`). -/
def mckayWormaldRawEdgeMultigraph {n : ℕ}
    (e : mckayWormaldPrescribedEdgeRaw n) :
    MckayWormaldMultigraph (Fin n) :=
  match e with
  | Sum.inl i => closeSwitchingSingleEdge i i
  | Sum.inr e => closeSwitchingSingleEdge e.1.1 e.1.2

/-- The multiplicity of the cell `(u, v)` in the one-edge multigraph of a raw occurrence. -/
def mckayWormaldRawEdgeIncidence {n : ℕ}
    (e : mckayWormaldPrescribedEdgeRaw n) (u v : Fin n) : ℕ :=
  (mckayWormaldRawEdgeMultigraph e).multiplicity u v

/-- Re-embeds a raw occurrence into `mckayWormaldPrescribedEdge n`, the occurrence type used by
the iteration theorems. -/
def mckayWormaldRawToPrescribed {n : ℕ}
    (e : mckayWormaldPrescribedEdgeRaw n) :
    mckayWormaldPrescribedEdge n :=
  match e with
  | Sum.inl i => Sum.inl i
  | Sum.inr e => Sum.inr ⟨e.1, e.2⟩

/-- The canonical occurrence list of `J` as a list of `mckayWormaldPrescribedEdge n`. -/
def mckayWormaldCanonicalEdgeList {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :
    List (mckayWormaldPrescribedEdge n) :=
  (mckayWormaldCanonicalRawEdgeList J).map mckayWormaldRawToPrescribed

/-- Adds the one-edge multigraphs of a list of occurrences to `H`, from left to right. -/
def mckayWormaldEdgeFold {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n)) :
    List (mckayWormaldPrescribedEdge n) → MckayWormaldMultigraph (Fin n) :=
  List.foldl (fun A e =>
    mckayWormaldMultigraphAdd A (mckayWormaldPrescribedEdgeMultigraph e)) H

theorem mckayWormaldRawToPrescribed_multigraph {n : ℕ}
    (e : mckayWormaldPrescribedEdgeRaw n) :
    mckayWormaldPrescribedEdgeMultigraph (mckayWormaldRawToPrescribed e) =
      mckayWormaldRawEdgeMultigraph e := by
  cases e <;> rfl

theorem mckayWormaldEdgeFold_append_singleton {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldPrescribedEdge n))
    (e : mckayWormaldPrescribedEdge n) :
    mckayWormaldEdgeFold H (l ++ [e]) =
      mckayWormaldMultigraphAdd (mckayWormaldEdgeFold H l)
        (mckayWormaldPrescribedEdgeMultigraph e) := by
  simp [mckayWormaldEdgeFold, List.foldl_append]

/-- The canonical raw list contributes exactly `μ_J(uv)` at each ordered cell `(u, v)`. -/
theorem mckayWormaldCanonicalRaw_incidence {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) (u v : Fin n) :
    ((mckayWormaldCanonicalRawEdgeList J).map
      (fun e => mckayWormaldRawEdgeIncidence e u v)).sum =
      J.multiplicity u v := by
  have hflatMapLoop
      (l : List (Fin n))
      (f : Fin n → List (mckayWormaldPrescribedEdgeRaw n))
      (g : mckayWormaldPrescribedEdgeRaw n → ℕ) :
      ((l.flatMap f).map g).sum =
        (l.map (fun b => ((f b).map g).sum)).sum := by
    induction l with
    | nil => simp
    | cons b bs ih => simp [ih]
  have hflatMapNonloop
      (l : List {uv : Fin n × Fin n // uv.1 < uv.2})
      (f : {uv : Fin n × Fin n // uv.1 < uv.2} →
        List (mckayWormaldPrescribedEdgeRaw n))
      (g : mckayWormaldPrescribedEdgeRaw n → ℕ) :
      ((l.flatMap f).map g).sum =
        (l.map (fun b => ((f b).map g).sum)).sum := by
    induction l with
    | nil => simp
    | cons b bs ih => simp [ih]
  have hreplicate
      (m : ℕ) (b : mckayWormaldPrescribedEdgeRaw n)
      (g : mckayWormaldPrescribedEdgeRaw n → ℕ) :
      ((List.replicate m b).map g).sum = m • g b := by
    induction m with
    | zero => simp
    | succ m ih => simp
  unfold mckayWormaldCanonicalRawEdgeList
  rw [List.map_append, List.sum_append]
  rw [hflatMapLoop, hflatMapNonloop]
  simp_rw [hreplicate]
  rw [Finset.sum_map_toList, Finset.sum_map_toList]
  simp only [nsmul_eq_mul]
  have hcell :
      (∑ x : Fin n, if u = x ∧ v = x then J.multiplicity x x else 0) +
        (∑ x : {uv : Fin n × Fin n // uv.1 < uv.2},
          if u = x.1.1 ∧ v = x.1.2 ∨ u = x.1.2 ∧ v = x.1.1
          then J.multiplicity x.1.1 x.1.2 else 0) =
        J.multiplicity u v := by
    by_cases huv : u = v
    · subst v
      have hloop :
          (∑ x : Fin n, if u = x ∧ u = x then J.multiplicity x x else 0) =
            J.multiplicity u u := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro b hb hbu
          rw [ite_eq_right]
          intro h
          exact hbu h.1.symm
        · simp
      have hnonloop :
          (∑ x : {uv : Fin n × Fin n // uv.1 < uv.2},
            if u = x.1.1 ∧ u = x.1.2 ∨ u = x.1.2 ∧ u = x.1.1
            then J.multiplicity x.1.1 x.1.2 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [ite_eq_right]
        intro h
        rcases h with h | h
        · have heq : x.1.1 = x.1.2 := h.1.symm.trans h.2
          exact (ne_of_lt x.2) heq
        · have heq : x.1.2 = x.1.1 := h.1.symm.trans h.2
          exact (ne_of_gt x.2) heq
      rw [hloop, hnonloop]
      simp
    · rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hloop :
            (∑ x : Fin n, if u = x ∧ v = x then J.multiplicity x x else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [ite_eq_right]
          intro h
          exact huv (h.1.trans h.2.symm)
        have hnonloop :
            (∑ x : {uv : Fin n × Fin n // uv.1 < uv.2},
              if u = x.1.1 ∧ v = x.1.2 ∨ u = x.1.2 ∧ v = x.1.1
              then J.multiplicity x.1.1 x.1.2 else 0) =
              J.multiplicity u v := by
          let p : {uv : Fin n × Fin n // uv.1 < uv.2} := ⟨(u, v), hlt⟩
          have hunique : ∀ x : {uv : Fin n × Fin n // uv.1 < uv.2},
              (u = x.1.1 ∧ v = x.1.2 ∨ u = x.1.2 ∧ v = x.1.1) ↔ x = p := by
            intro x
            constructor
            · intro hx
              rcases hx with hx | hx
              · apply Subtype.ext
                apply Prod.ext <;> simp [p, hx.1, hx.2]
              · exfalso
                have hreverse : x.1.2 < x.1.1 := by
                  simpa [hx.1, hx.2] using hlt
                exact (lt_asymm x.2 hreverse)
            · intro hx
              subst x
              simp [p]
          rw [Finset.sum_eq_single p]
          · simp [p]
          · intro b hb hbp
            simp [hunique b, hbp]
          · simp
        rw [hloop, hnonloop]
        simp
      · have hloop :
            (∑ x : Fin n, if u = x ∧ v = x then J.multiplicity x x else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [ite_eq_right]
          intro h
          exact huv (h.1.trans h.2.symm)
        have hnonloop :
            (∑ x : {uv : Fin n × Fin n // uv.1 < uv.2},
              if u = x.1.1 ∧ v = x.1.2 ∨ u = x.1.2 ∧ v = x.1.1
              then J.multiplicity x.1.1 x.1.2 else 0) =
              J.multiplicity u v := by
          let p : {uv : Fin n × Fin n // uv.1 < uv.2} := ⟨(v, u), hgt⟩
          have hunique : ∀ x : {uv : Fin n × Fin n // uv.1 < uv.2},
              (u = x.1.1 ∧ v = x.1.2 ∨ u = x.1.2 ∧ v = x.1.1) ↔ x = p := by
            intro x
            constructor
            · intro hx
              rcases hx with hx | hx
              · exfalso
                have hreverse : x.1.2 < x.1.1 := by
                  simpa [hx.1, hx.2] using hgt
                exact (lt_asymm x.2 hreverse)
              · apply Subtype.ext
                apply Prod.ext <;> simp [p, hx.1, hx.2]
            · intro hx
              subst x
              simp [p]
          rw [Finset.sum_eq_single p]
          · simp [p, J.multiplicity_comm]
          · intro b hb hbp
            simp [hunique b, hbp]
          · simp
        rw [hloop, hnonloop]
        simp
  simpa [mckayWormaldRawEdgeIncidence, mckayWormaldRawEdgeMultigraph,
    mckayWormaldRawLoopOccurrence, mckayWormaldRawNonloopOccurrence,
    closeSwitchingSingleEdge] using hcell

/-- The canonical list of `J` contributes exactly `μ_J(uv)` at each ordered cell `(u, v)`. -/
theorem mckayWormaldCanonical_incidence {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) (u v : Fin n) :
    ((mckayWormaldCanonicalEdgeList J).map
      (fun e => (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v)).sum =
      J.multiplicity u v := by
  unfold mckayWormaldCanonicalEdgeList
  rw [List.map_map]
  have hpoint : ∀ e : mckayWormaldPrescribedEdgeRaw n,
      (mckayWormaldPrescribedEdgeMultigraph (mckayWormaldRawToPrescribed e)).multiplicity u v =
        (mckayWormaldRawEdgeMultigraph e).multiplicity u v := by
    intro e
    exact congrArg (fun A => A.multiplicity u v)
      (mckayWormaldRawToPrescribed_multigraph e)
  change ((mckayWormaldCanonicalRawEdgeList J).map
      (fun e =>
        (mckayWormaldPrescribedEdgeMultigraph
          (mckayWormaldRawToPrescribed e)).multiplicity u v)).sum =
    J.multiplicity u v
  have hmap :
      ((mckayWormaldCanonicalRawEdgeList J).map
        (fun e =>
          (mckayWormaldPrescribedEdgeMultigraph
            (mckayWormaldRawToPrescribed e)).multiplicity u v)).sum =
        ((mckayWormaldCanonicalRawEdgeList J).map
          (fun e => (mckayWormaldRawEdgeMultigraph e).multiplicity u v)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact hpoint e
  rw [hmap]
  exact mckayWormaldCanonicalRaw_incidence J u v

theorem mckayWormaldEdgeFold_multiplicity {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldPrescribedEdge n)) (u v : Fin n) :
    (mckayWormaldEdgeFold H l).multiplicity u v =
      List.foldl (fun a e => a +
        (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v)
        (H.multiplicity u v) l := by
  induction l generalizing H with
  | nil => rfl
  | cons e es ih =>
      change (mckayWormaldEdgeFold
        (mckayWormaldMultigraphAdd H
          (mckayWormaldPrescribedEdgeMultigraph e)) es).multiplicity u v = _
      rw [ih]
      rfl

/-- Adding the canonical occurrences of `J` to `H` one at a time produces `H + J`. -/
theorem mckayWormaldEdgeFold_canonical_eq_add {n : ℕ}
    (H J : MckayWormaldMultigraph (Fin n)) :
    mckayWormaldEdgeFold H (mckayWormaldCanonicalEdgeList J) =
      mckayWormaldMultigraphAdd H J := by
  have hfoldl (u v : Fin n) (a : ℕ) (l : List (mckayWormaldPrescribedEdge n)) :
      List.foldl (fun x e => x +
        (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v) a l =
        a + (l.map (fun e =>
          (mckayWormaldPrescribedEdgeMultigraph e).multiplicity u v)).sum := by
    induction l generalizing a with
    | nil => simp
    | cons e es ih =>
        simp only [List.foldl]
        rw [ih]
        simp [add_assoc]
  have hext : ∀ (A B : MckayWormaldMultigraph (Fin n)),
      (∀ u v, A.multiplicity u v = B.multiplicity u v) → A = B := by
    intro A B h
    cases A with
    | mk Am Ac =>
      cases B with
      | mk Bm Bc =>
          congr
          funext u v
          exact h u v
  apply hext
  intro u v
  rw [mckayWormaldEdgeFold_multiplicity]
  have hfold := hfoldl u v (H.multiplicity u v)
    (mckayWormaldCanonicalEdgeList J)
  rw [hfold, mckayWormaldCanonical_incidence]
  rfl

end
end
end Games.FeigeKilian
