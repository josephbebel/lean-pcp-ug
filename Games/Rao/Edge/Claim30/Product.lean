import Games.Rao.Edge.Claim30.Bridge

/-!
# Claim 30 of Rao: the product comparison for the target edge under `W_S`

This file is part of the proof of Claim 30 in Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*. For each heavy value `x = (R, A)` (full public variable and Alice's answers on
`S`), the heavy event `H` is determined by `x`, so the law of the target edge `E_i` given `x` is the
same under `W_S` and under `W_S ∧ H`. The product tensorization estimate proved under `W_S ∧ H`
(`edgeRaoFullAliceHeavy_condLawGiven_fullPublicSelectedAlice_edge_tv_sum_le_pi`) therefore bounds
`∑_{i ∉ S} tv(E_i | x, κ_i(x))` by `√(|[n] \ S| · log₂(1 / m(x)))` on the source conditioned on
`W_S`, where `κ_i(x)` is the unconditioned law of the edge given the public view of coordinate `i`
and `m(x)` is the `W_S ∧ H` mass of the fiber. Inserting this into
`edgeRaoConditionedSource_full_kernel_tv_avg_le_of_subevent_fiber_clean` gives the averaged
comparison `13β` between the true law of `((R, A), E_i)` and its product resampling.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- On a heavy fiber `x = (R, A)`, the event `H` is determined by `x`, so the conditional law of
the target edge `E_i` given `x` is the same on the source conditioned on `W_S` and on the source
conditioned on `W_S ∧ H`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyPublicFiber_raw_condLawGiven_targetEdge_eq_heavy
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β)
    (i : edgeRaoOutsideIndex S) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
    let μW : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let μH : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by
        simpa [τ] using G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS)
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    FDist.condLawGiven μW Xvar (edgeRaoTargetEdge (E := E) i.1) x.1 =
      FDist.condLawGiven μH Xvar (edgeRaoTargetEdge (E := E) i.1) x.1 := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let hH := G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS
  let μW : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let μH : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  have hxpos :
      G.edgeRaoFullAliceHeavyEventFiberMass n σ S τ (x.1).1 (x.1).2 ≠ 0 := by
    simpa [edgeRaoFullAliceHeavyPublicFiber, edgeRaoFullAliceHeavyEventFiberMass, τ] using x.2
  have hheavyAt :
      G.edgeRaoFullAliceHeavyAt n σ S τ (x.1).1 (x.1).2 := by
    exact G.edgeRaoFullAlice_publicEventFiberMass_pos_to_heavyAt
      n σ S τ (x.1).1 (x.1).2 (by
        simpa [edgeRaoFullAliceHeavyEventFiberMass] using hxpos)
  have hraw : (G.edgeRaoSource n).probNNReal
      (fun rv => G.rawWinsOn n σ S rv.1) ≠ 0 := by
    rw [G.edgeRaoSource_rawWinsOnProbNNReal n σ S]
    exact hS
  have hWH : (G.edgeRaoSource n).probNNReal
      (fun rv => G.rawWinsOn n σ S rv.1 ∧
        G.edgeRaoFullAliceHeavy n σ S τ rv) ≠ 0 := by
    convert hH using 1
    exact
      @FDist.probNNReal_congr _ _ (G.edgeRaoSource n)
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S) rv)
        inferInstance
        (EdgeProjectionGame.edgeRaoFullAliceHeavyEventDecidable G n σ S
          (5 * β ^ 2 * G.rawWinsOnProb n σ S))
        (fun rv => by simp [τ])
  have hcondW :
      (G.edgeRaoSource n).cond (fun rv => G.rawWinsOn n σ S rv.1) hraw =
        G.edgeRaoConditionedSource n σ S hS := by
    dsimp [edgeRaoConditionedSource]
  have hcondH :
      (G.edgeRaoSource n).cond
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv)
          hWH =
        G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by simpa [τ] using hH) := by
    dsimp [edgeRaoFullAliceHeavyConditionedSource]
    exact
      @FDist.cond_congr _ _ (G.edgeRaoSource n)
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        (fun rv =>
          G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv)
        inferInstance
        (EdgeProjectionGame.edgeRaoFullAliceHeavyEventDecidable G n σ S τ)
        (fun _ => Iff.rfl)
        hWH
        (by simpa [τ] using hH)
  have hforce :
      ∀ rv, G.rawWinsOn n σ S rv.1 → Xvar rv = x.1 →
        G.edgeRaoFullAliceHeavy n σ S τ rv := by
    intro rv _hraw hx
    have hr : G.edgeRaoFullR n S rv.1 rv.2 = (x.1).1 := (Prod.ext_iff.mp hx).1
    have ha : G.edgeRaoSelectedAlice n σ S rv = (x.1).2 := (Prod.ext_iff.mp hx).2
    have haA : G.edgeRaoA n σ S rv.1 = (x.1).2 := by
      simpa [edgeRaoSelectedAlice] using ha
    simpa [edgeRaoFullAliceHeavy, Xvar, hr, haA] using hheavyAt
  have hfiber_pos_local :
      (((G.edgeRaoFullAliceHeavyConditionedSource n σ S τ
          (by simpa [τ] using hH)).map Xvar).p x.1 ≠ 0) := by
    exact
      G.edgeRaoFullAliceHeavy_conditionedSource_fullPublicSelectedAlice_pos_of_publicEventFiberMass_pos
        n σ S τ (by simpa [τ] using hH) (x.1).1 (x.1).2 (by
          simpa [edgeRaoFullAliceHeavyEventFiberMass] using hxpos)
  have hfiber_pos :
      (((G.edgeRaoSource n).cond
          (fun rv => G.rawWinsOn n σ S rv.1 ∧
            G.edgeRaoFullAliceHeavy n σ S τ rv)
          hWH).map Xvar).p x.1 ≠ 0 := by
    rw [hcondH]
    exact hfiber_pos_local
  have hgeneric :=
    FDist.condLawGiven_cond_eq_cond_subcondition_of_forces_event
      (μ := G.edgeRaoSource n)
      (W := fun rv => G.rawWinsOn n σ S rv.1)
      (H := fun rv => G.edgeRaoFullAliceHeavy n σ S τ rv)
      (Fine := Xvar)
      (Zvar := edgeRaoTargetEdge (E := E) i.1)
      (f := x.1)
      hraw
      hWH
      hforce
      hfiber_pos
  rw [hcondW, hcondH] at hgeneric
  simpa [μW, μH, Xvar, edgeRaoSelectedAlice] using hgeneric

/-- On a heavy fiber `x = (R, A)`, under `0 < β < 1/18`, the sum over `i ∉ S` of the total variation
(TV) distance between the law of `E_i` given `x` on the source conditioned on `W_S` and the
unconditioned law of the edge given the public view of coordinate `i` is at most
`√(|[n] \ S| · log₂(1 / m(x)))`, where `m(x)` is the `W_S ∧ H` mass of the fiber. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyPublicFiber_raw_targetEdge_product_tv_sum_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let κ : edgeRaoOutsideIndex S → FDist E := fun i =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic (x.1).1 i.1)
    (∑ i : edgeRaoOutsideIndex S,
      FDist.tv
        (FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
        (κ i)) ≤
      Real.sqrt
        ((Fintype.card (edgeRaoOutsideIndex S) : ℝ) *
          log2
            (((G.edgeRaoFullAliceHeavyEventFiberMass n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S)
              (x.1).1 (x.1).2 : ℝ))⁻¹)) := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let τ : ℝ := 5 * β ^ 2 * G.rawWinsOnProb n σ S
  let μW : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let hH := G.edgeRaoFullAlice_heavy_event_pos n σ S hβ hsmall hS
  let μH : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoFullAliceHeavyConditionedSource n σ S τ (by simpa [τ] using hH)
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let κ : edgeRaoOutsideIndex S → FDist E := fun i =>
    ((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
        (G.edgeRaoFullCoordPublicOfPublic (x.1).1 i.1)
  have hxpos :
      G.edgeRaoFullAliceHeavyEventFiberMass n σ S τ (x.1).1 (x.1).2 ≠ 0 := by
    simpa [edgeRaoFullAliceHeavyPublicFiber, edgeRaoFullAliceHeavyEventFiberMass, τ] using x.2
  have hpoint :
      ∀ i : edgeRaoOutsideIndex S,
        FDist.condLawGiven μW Xvar (edgeRaoTargetEdge (E := E) i.1) x.1 =
          FDist.condLawGiven μH Xvar (edgeRaoTargetEdge (E := E) i.1) x.1 := by
    intro i
    simpa [μW, μH, Xvar, τ] using
      G.edgeRaoFullAliceHeavyPublicFiber_raw_condLawGiven_targetEdge_eq_heavy
        n σ S hβ hsmall hS x i
  have hlocal :=
    G.edgeRaoFullAliceHeavy_condLawGiven_fullPublicSelectedAlice_edge_tv_sum_le_pi
      n σ S τ (by simpa [τ] using hH) (x.1).1 (x.1).2 (by
        simpa [edgeRaoFullAliceHeavyEventFiberMass] using hxpos)
  calc
    (∑ i : edgeRaoOutsideIndex S,
      FDist.tv
        (FDist.condLawGiven μW Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
        (κ i))
        =
      ∑ i : edgeRaoOutsideIndex S,
        FDist.tv
          (FDist.condLawGiven μH Xvar (edgeRaoTargetEdge (E := E) i.1) x.1)
          (κ i) := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [hpoint i]
    _ ≤
      Real.sqrt
        ((Fintype.card (edgeRaoOutsideIndex S) : ℝ) *
          log2
            (((G.edgeRaoFullAliceHeavyEventFiberMass n σ S
              (5 * β ^ 2 * G.rawWinsOnProb n σ S)
              (x.1).1 (x.1).2 : ℝ))⁻¹)) := by
        simpa [μH, Xvar, κ, τ, edgeRaoOutsideIndex, edgeRaoFullAliceHeavyEventFiberMass]
          using hlocal

/-- Under `0 < β < 1/18` and the hypotheses of Lemma 17, on the source conditioned on `W_S`, the
average over `i ∉ S` of the TV distance between the true law of `((R, A), E_i)` and the product
law in which `E_i` is resampled from the unconditioned edge law given the public view of
coordinate `i` is at most `13β`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hsmall : β < (1 : ℝ) / 18)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
      fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
    let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
      fun x i =>
        ((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)
    ((∑ i : I,
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
        ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))) /
        (Fintype.card I : ℝ)) ≤
      13 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let Kfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i => FDist.condLawGiven μ Xvar (edgeRaoTargetEdge (E := E) i.1) x
  let Lfull : EdgeRaoFullR G n × (Fin n → Option A) → I → FDist E :=
    fun x i =>
      ((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)
  let K : G.edgeRaoFullAliceHeavyPublicFiber n σ S β → I → FDist E :=
    fun x i => Kfull x.1 i
  let L : G.edgeRaoFullAliceHeavyPublicFiber n σ S β → I → FDist E :=
    fun x i => Lfull x.1 i
  have hfiber :
      ∀ x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β,
        (∑ i : I, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card I : ℝ) *
              log2
                (((G.edgeRaoFullAliceHeavyEventFiberMass n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S)
                  (x.1).1 (x.1).2 : ℝ))⁻¹)) := by
    intro x
    simpa [μ, Xvar, I, K, L, Kfull, Lfull] using
      G.edgeRaoFullAliceHeavyPublicFiber_raw_targetEdge_product_tv_sum_le
        n σ S hβ hsmall hS x
  simpa [μ, Xvar, I, Kfull, Lfull, K, L] using
    G.edgeRaoConditionedSource_full_kernel_tv_avg_le_of_subevent_fiber_clean
      n σ S hβ hsmall hS hsize hdense
      (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
      (by intro x i; rfl)
      (by intro x i; rfl)
      hfiber

end

end

end Games.Rao
