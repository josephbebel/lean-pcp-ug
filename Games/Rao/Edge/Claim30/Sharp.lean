import Games.Rao.Edge.Claim30.Paper
import Games.Rao.Edge.Claim30.Endpoint
import Games.Rao.Edge.Claim30.FixedBranchEndpoint
import Games.Rao.Edge.SharpCorollary27

/-!
# Claim 30 of Rao with sharper constants

This file repeats the chain of comparisons behind Claim 30 of Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, using the sharper form of Corollary 27 proved in
`Games.Rao.Edge.SharpCorollary27`. The tensorization estimate on the heavy fibers costs `3β` in
total variation (TV) distance, and returning from the Alice-heavy event `W_S ∧ H` to `W_S` adds the
discarded mass, giving `4β` in place of the `13β` of `Games.Rao.Edge.Claim30.Bridge`. Each later
step is the same as in the corresponding file: mapping to the printed variable `(E_i, A, R_{-i})`
and splitting by the mask bit `V_i` (`4β`, as in `Games.Rao.Edge.Claim30.Paper` and
`Games.Rao.Edge.Claim30.BranchWeighted`), passing to the revealed endpoint (`4β`), drawing the
endpoint from `q` (`5β`), and fixing one value of `V_i` (`10β`). All results assume `0 < β < 1/18`
and the hypotheses of Lemma 17.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

local instance _root_.Games.EdgeProjectionGame.edgeRaoClaim30SharpSourceRawWinsDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (fun rv : (Fin n → E) × (Fin n → Bool) => G.rawWinsOn n σ S rv.1) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoClaim30SharpFullAliceHeavyDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred (G.edgeRaoFullAliceHeavy n σ S τ) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.EdgeProjectionGame.edgeRaoClaim30SharpFullAliceHeavyEventDecidable
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (τ : ℝ) :
    DecidablePred
      (fun rv => G.rawWinsOn n σ S rv.1 ∧ G.edgeRaoFullAliceHeavy n σ S τ rv) := by
  classical
  exact Classical.decPred _

/-- Corollary 27 under `W_S` with the heavy-discard term absorbed, with constant `4β`: the
statement of `edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber_clean` with
`13β` improved to `4β`, using the sharper `3β` tensorization bound on the heavy fibers and the
same discarded-mass estimate. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber_clean_four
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
        G.rawWinsOnProb n σ S)
    (hW :
      FDist.publicFiberEventMassNNReal
        ((G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2)
        (G.edgeRaoFullAliceRawEventFiberMass n σ S) ≠ 0)
    {α : Type*} [Fintype α]
    (K L :
      G.edgeRaoFullAliceHeavyPublicFiber n σ S β →
        edgeRaoOutsideIndex S → FDist α)
    (Kfull Lfull :
      EdgeRaoFullR G n × (Fin n → Option A) →
        edgeRaoOutsideIndex S → FDist α)
    (hK :
      ∀ x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β,
        ∀ i, Kfull x.1 i = K x i)
    (hL :
      ∀ x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β,
        ∀ i, Lfull x.1 i = L x i)
    (hfiber :
      ∀ x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β,
        (∑ i : edgeRaoOutsideIndex S, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card (edgeRaoOutsideIndex S) : ℝ) *
              log2
                (((G.edgeRaoFullAliceHeavyEventFiberMass n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S)
                  (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    let η : FDist (EdgeRaoFullR G n) :=
      (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
    let mW : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
      G.edgeRaoFullAliceRawEventFiberMass n σ S
    let postW : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
      FDist.publicFiberPosteriorFull η mW hW
    let I : Type := edgeRaoOutsideIndex S
    ((∑ i : I,
      FDist.tv
        (postW.bind fun x => (Kfull x i).map fun a => (x, a))
        (postW.bind fun x => (Lfull x i).map fun a => (x, a))) /
        (Fintype.card I : ℝ)) ≤
      4 * β := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let mW : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    G.edgeRaoFullAliceRawEventFiberMass n σ S
  let mH : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    G.edgeRaoFullAliceHeavyEventFiberMass n σ S
      (5 * β ^ 2 * G.rawWinsOnProb n σ S)
  let postW : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull η mW hW
  let I : Type := edgeRaoOutsideIndex S
  have hE : FDist.publicFiberEventMassNNReal η mW ≠ 0 := by
    simpa [η, mW] using hW
  have hE' : FDist.publicFiberEventMassNNReal η mH ≠ 0 := by
    simpa [η, mH, edgeRaoFullAliceHeavyEventFiberMass] using
      G.edgeRaoFullAlice_publicEventFiberMass_heavy_eventMassNNReal_ne_zero
        n σ S hβ hsmall hS
  have hm_le : ∀ r a, mH r a ≤ mW r a := by
    intro r a
    simpa [mW, mH, edgeRaoFullAliceRawEventFiberMass,
      edgeRaoFullAliceHeavyEventFiberMass] using
      G.edgeRaoFullAlice_publicEventFiberMass_le_rawWins
        n σ S (5 * β ^ 2 * G.rawWinsOnProb n σ S) r a
  have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty :=
    edgeRaoOutside_nonempty_of_log_size S hβ hsmall hsize
  have hcardNat :
      Fintype.card I = ((Finset.univ : Finset (Fin n)) \ S).card := by
    simpa [I, edgeRaoOutsideIndex] using
      Fintype.card_coe ((Finset.univ : Finset (Fin n)) \ S)
  have hIne : Fintype.card I ≠ 0 := by
    have hpos : 0 < Fintype.card I := by
      rw [hcardNat]
      exact hout.card_pos
    exact Nat.ne_of_gt hpos
  have hsub :
      ((∑ i : I,
        FDist.tv
          ((FDist.publicFiberPosteriorFull η mH hE').bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull η mH hE').bind fun x =>
            (Lfull x i).map fun a => (x, a))) /
          (Fintype.card I : ℝ)) ≤
        3 * β := by
    simpa [η, mH, I, edgeRaoOutsideIndex, edgeRaoFullAliceHeavyPublicFiber,
      edgeRaoFullAliceHeavyEventFiberMass] using
      G.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_fiber_three
        n σ S hβ hsmall hS hsize hdense
        (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
        hK hL hfiber
  have hmain :
      ((∑ i : I,
        FDist.tv
          ((FDist.publicFiberPosteriorFull η mW hE).bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull η mW hE).bind fun x =>
            (Lfull x i).map fun a => (x, a))) /
          (Fintype.card I : ℝ)) ≤
        3 * β +
          2 * (1 - FDist.publicFiberEventMass η mH /
            FDist.publicFiberEventMass η mW) :=
    FDist.mixed_publicFiber_kernel_tv_avg_le_of_subposterior_fintype
      (η := η) (m := mW) (m' := mH) hE hE' hm_le Kfull Lfull
      (hι := hIne) hsub
  have hdiscard :
      1 - FDist.publicFiberEventMass η mH / FDist.publicFiberEventMass η mW ≤
        5 * β ^ 2 := by
    simpa [η, mW, mH, edgeRaoFullAliceHeavyEventFiberMass,
      edgeRaoFullAliceRawEventFiberMass] using
      G.edgeRaoFullAlice_publicFiber_heavy_discard_le n σ S hβ hS
  calc
    ((∑ i : I,
      FDist.tv
        (postW.bind fun x => (Kfull x i).map fun a => (x, a))
        (postW.bind fun x => (Lfull x i).map fun a => (x, a))) /
        (Fintype.card I : ℝ)) ≤
      3 * β + 2 * (1 - FDist.publicFiberEventMass η mH /
        FDist.publicFiberEventMass η mW) := by
        simpa [postW, hE] using hmain
    _ ≤ 3 * β + 2 * (5 * β ^ 2) := by
          nlinarith
    _ ≤ 4 * β := by
          nlinarith [hβ, hsmall]

/-- `edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber_clean_four` with the
posterior of `(R, A)` given `W_S` written as the image of the source conditioned on winning `S`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_full_kernel_tv_avg_le_of_subevent_fiber_clean_four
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
        G.rawWinsOnProb n σ S)
    {α : Type*} [Fintype α]
    (K L :
      G.edgeRaoFullAliceHeavyPublicFiber n σ S β →
        edgeRaoOutsideIndex S → FDist α)
    (Kfull Lfull :
      EdgeRaoFullR G n × (Fin n → Option A) →
        edgeRaoOutsideIndex S → FDist α)
    (hK :
      ∀ x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β,
        ∀ i, Kfull x.1 i = K x i)
    (hL :
      ∀ x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β,
        ∀ i, Lfull x.1 i = L x i)
    (hfiber :
      ∀ x : G.edgeRaoFullAliceHeavyPublicFiber n σ S β,
        (∑ i : edgeRaoOutsideIndex S, FDist.tv (K x i) (L x i)) ≤
          Real.sqrt
            ((Fintype.card (edgeRaoOutsideIndex S) : ℝ) *
              log2
                (((G.edgeRaoFullAliceHeavyEventFiberMass n σ S
                  (5 * β ^ 2 * G.rawWinsOnProb n σ S)
                  (x.1).1 (x.1).2 : ℝ))⁻¹))) :
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    ((∑ i : I,
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun a => (x, a))
        ((μ.map Xvar).bind fun x => (Lfull x i).map fun a => (x, a))) /
        (Fintype.card I : ℝ)) ≤
      4 * β := by
  classical
  let η : FDist (EdgeRaoFullR G n) :=
    (G.edgeRaoSource n).map fun rv => G.edgeRaoFullR n S rv.1 rv.2
  let mW : EdgeRaoFullR G n → (Fin n → Option A) → NNReal :=
    G.edgeRaoFullAliceRawEventFiberMass n σ S
  let hW : FDist.publicFiberEventMassNNReal η mW ≠ 0 := by
    simpa [η, mW, edgeRaoFullAliceRawEventFiberMass] using
      G.edgeRaoFullAlice_publicEventFiberMass_rawWins_eventMassNNReal_ne_zero n σ S hS
  let postW : FDist (EdgeRaoFullR G n × (Fin n → Option A)) :=
    FDist.publicFiberPosteriorFull η mW hW
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  have hclean :
      ((∑ i : I,
        FDist.tv
          (postW.bind fun x => (Kfull x i).map fun a => (x, a))
          (postW.bind fun x => (Lfull x i).map fun a => (x, a))) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    simpa [η, mW, postW, I] using
      G.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber_clean_four
        n σ S hβ hsmall hS hsize hdense hW
        (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
        hK hL hfiber
  have hpost : postW = μ.map Xvar := by
    simpa [η, mW, postW, μ, Xvar] using
      G.edgeRaoFullAliceRaw_publicFiberPosteriorFull_eq_conditioned_map n σ S hS hW
  rw [hpost] at hclean
  simpa [μ, Xvar, I] using hclean

/-- On the source conditioned on `W_S`, the true law of `((R, A), E_i)` and its product resampling
are within total variation distance `4β` on average over `i ∉ S` (the sharp form of
`avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le_four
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
      4 * β := by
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
    G.edgeRaoConditionedSource_full_kernel_tv_avg_le_of_subevent_fiber_clean_four
      n σ S hβ hsmall hS hsize hdense
      (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
      (by intro x i; rfl)
      (by intro x i; rfl)
      hfiber

/-- The bound `4β` for the printed variable `(E_i, (A, R_{-i}))` (the sharp form of
`avgOutside_edgeRaoConditionedSource_paperARMinus_productTargetTv_le`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_paperARMinus_productTargetTv_le_four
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
    let Lprod : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)
    ((∑ i : I,
      FDist.tv
        (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        (Lprod i)) /
        (Fintype.card I : ℝ)) ≤
      4 * β := by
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
  let Lprod : I → FDist (E × ((Fin n → Option A) × EdgeRaoR G n)) := fun i =>
    (μ.map Xvar).bind fun x => (Lfull x i).map fun e =>
      (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)
  have hfull :
      ((∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
          ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    simpa [μ, Xvar, I, Kfull, Lfull] using
      G.avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le_four
        n σ S hβ hsmall hS hsize hdense
  have hmapped :
      ((∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
          (Lprod i)) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    let mappedTv : I → ℝ := fun i =>
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
          (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
        (Lprod i)
    let packedTv : I → ℝ := fun i =>
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
        ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))
    have hpoint : ∀ i : I, mappedTv i ≤ packedTv i := by
      intro i
      dsimp [mappedTv, packedTv, Lprod]
      exact FDist.tv_bind_kernel_map_le_packed
        (μ.map Xvar) (fun x => Kfull x i) (fun x => Lfull x i)
        (fun x e => (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    have hsum : (∑ i : I, mappedTv i) ≤ ∑ i : I, packedTv i :=
      Finset.sum_le_sum (by
        intro i _hi
        exact hpoint i)
    have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    calc
      (∑ i : I, mappedTv i) / (Fintype.card I : ℝ) ≤
          (∑ i : I, packedTv i) / (Fintype.card I : ℝ) := by
            exact div_le_div_of_nonneg_right hsum hcard_nonneg
      _ ≤ 4 * β := by
            simpa [mappedTv, packedTv] using hfull
  have htrue :
      ∀ i : I,
        (μ.map Xvar).bind (fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)) =
          μ.map fun rv =>
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv) := by
    intro i
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i.1
    have hbind :=
      FDist.bind_condLawGiven_map_pair_eq_map
        μ Xvar Evar
        (fun x e => (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    calc
      (μ.map Xvar).bind (fun x => (Kfull x i).map fun e =>
          (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
          =
        μ.map fun rv =>
          (Evar rv, G.edgeRaoPaperARMinusOfFullPublic S i.1 (Xvar rv)) := by
            simpa [Kfull, Evar] using hbind
      _ =
        μ.map fun rv =>
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv) := by
            apply FDist.ext
            intro z
            rw [FDist.map_apply, FDist.map_apply]
            apply FDist.probNNReal_congr
            intro rv
            dsimp [Xvar, Evar]
            rw [G.edgeRaoPaperARMinusOfFullPublic_fullR_selectedAlice n σ S i.1 rv]
  calc
    (∑ i : I,
      FDist.tv
        (μ.map fun rv => (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
        (Lprod i)) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
          (Lprod i)) /
          (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        rw [htrue i]
    _ ≤ 4 * β := hmapped

/-- The bound `4β` with the mask bit `V_i` kept as a separate first component (the sharp form of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_productTargetTv_le`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_productTargetTv_le_four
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
    let Lprod : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I,
      FDist.tv
        (μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv)))
        (Lprod i)) /
        (Fintype.card I : ℝ)) ≤
      4 * β := by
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
  let Lprod : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x => (Lfull x i).map fun e =>
      ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
        (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have hfull :
      ((∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
          ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    simpa [μ, Xvar, I, Kfull, Lfull] using
      G.avgOutside_edgeRaoConditionedSource_publicFiber_targetEdge_productTv_le_four
        n σ S hβ hsmall hS hsize hdense
  have hmapped :
      ((∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
          (Lprod i)) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    let mappedTv : I → ℝ := fun i =>
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
        (Lprod i)
    let packedTv : I → ℝ := fun i =>
      FDist.tv
        ((μ.map Xvar).bind fun x => (Kfull x i).map fun e => (x, e))
        ((μ.map Xvar).bind fun x => (Lfull x i).map fun e => (x, e))
    have hpoint : ∀ i : I, mappedTv i ≤ packedTv i := by
      intro i
      dsimp [mappedTv, packedTv, Lprod]
      exact FDist.tv_bind_kernel_map_le_packed
        (μ.map Xvar) (fun x => Kfull x i) (fun x => Lfull x i)
        (fun x e =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
    have hsum : (∑ i : I, mappedTv i) ≤ ∑ i : I, packedTv i :=
      Finset.sum_le_sum (by
        intro i _hi
        exact hpoint i)
    have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    calc
      (∑ i : I, mappedTv i) / (Fintype.card I : ℝ) ≤
          (∑ i : I, packedTv i) / (Fintype.card I : ℝ) := by
            exact div_le_div_of_nonneg_right hsum hcard_nonneg
      _ ≤ 4 * β := by
            simpa [mappedTv, packedTv] using hfull
  have htrue :
      ∀ i : I,
        (μ.map Xvar).bind (fun x => (Kfull x i).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))) =
          μ.map fun rv =>
            ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
              (edgeRaoTargetEdge (E := E) i.1 rv,
                G.edgeRaoPaperARMinusVar n σ S i.1 rv)) := by
    intro i
    let Evar : ((Fin n → E) × (Fin n → Bool)) → E :=
      edgeRaoTargetEdge (E := E) i.1
    have hbind :=
      FDist.bind_condLawGiven_map_pair_eq_map
        μ Xvar Evar
        (fun x e =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
    calc
      (μ.map Xvar).bind (fun x => (Kfull x i).map fun e =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
            (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
          =
        μ.map fun rv =>
          ((G.edgeRaoARMinusOfFullPublic S i.1 (Xvar rv)).2.mask i.1,
            (Evar rv, G.edgeRaoPaperARMinusOfFullPublic S i.1 (Xvar rv))) := by
            simpa [Kfull, Evar] using hbind
      _ =
        μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv)) := by
            apply FDist.ext
            intro z
            rw [FDist.map_apply, FDist.map_apply]
            apply FDist.probNNReal_congr
            intro rv
            dsimp [Xvar, Evar]
            rw [G.edgeRaoARMinusOfFullPublic_fullR_selectedAlice n σ S i.1 rv]
            rw [G.edgeRaoPaperARMinusOfFullPublic_fullR_selectedAlice n σ S i.1 rv]
  calc
    (∑ i : I,
      FDist.tv
        (μ.map fun rv =>
          ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv)))
        (Lprod i)) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I,
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x)))
          (Lprod i)) /
          (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        rw [htrue i]
    _ ≤ 4 * β := hmapped

/-- The bound `4β` written as an average over `V_i` of the TV distances between the laws
conditioned on `V_i = b` (the sharp form of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fiberTv_le`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fiberTv_le_four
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
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      μ.map fun rv =>
        ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv))
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I,
      FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
        (fun b => (Q i).condFst b)) /
        (Fintype.card I : ℝ)) ≤
      4 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    μ.map fun rv =>
      ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have htv :
      ((∑ i : I, FDist.tv (P i) (Q i)) / (Fintype.card I : ℝ)) ≤ 4 * β := by
    simpa [μ, Xvar, I, P, Q] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_productTargetTv_le_four
        n σ S hβ hsmall hS hsize hdense
  have hpoint :
      ∀ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b) =
          FDist.tv (P i) (Q i) := by
    intro i
    have hfst : (P i).map Prod.fst = (Q i).map Prod.fst := by
      simpa [μ, Xvar, I, P, Q] using
        G.edgeRaoConditionedSource_branchPaperARMinus_productTarget_fst_marginal_eq
          n σ S hS i.1
    exact (FDist.tv_eq_fiberTv_condFst_of_map_fst_eq (P i) (Q i) hfst).symm
  calc
    (∑ i : I,
      FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
        (fun b => (Q i).condFst b)) /
        (Fintype.card I : ℝ)
        =
      (∑ i : I, FDist.tv (P i) (Q i)) / (Fintype.card I : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        exact hpoint i
    _ ≤ 4 * β := htv

/-- Claim 30 averaged over `V_i`, with constant `4β` and the true conditioned law identified with
the unconditioned law of `(E_i, (A, R_{-i}))` (the sharp form of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_branchWeightedTv_le`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_branchWeightedTv_le_four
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
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv
          (μ.map fun rv =>
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          ((Q i).condFst b)) /
        (Fintype.card I : ℝ)) ≤
      4 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let P : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    μ.map fun rv =>
      ((G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1,
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  have hfiber :
      ((∑ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
          (fun b => (Q i).condFst b)) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    simpa [μ, Xvar, I, P, Q] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_fiberTv_le_four
        n σ S hβ hsmall hS hsize hdense
  have hpoint :
      ∀ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
            (fun b => (Q i).condFst b) =
          ∑ b : Bool,
            (edgeRaoFairBool.p b : ℝ) *
              FDist.tv
                (μ.map fun rv =>
                  (edgeRaoTargetEdge (E := E) i.1 rv,
                    G.edgeRaoPaperARMinusVar n σ S i.1 rv))
                ((Q i).condFst b) := by
    intro i
    have hbase : (P i).map Prod.fst = edgeRaoFairBool := by
      calc
        (P i).map Prod.fst =
            μ.map (fun rv => (G.edgeRaoARMinusVar n σ S i.1 rv).2.mask i.1) := by
          dsimp [P]
          rw [FDist.map_map]
        _ = edgeRaoFairBool := by
          simpa [μ] using
            G.edgeRaoConditionedSource_arMinusTargetMask_marginal n σ S hS i.1
    calc
      FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
          (fun b => (Q i).condFst b) =
        ∑ b : Bool,
          (((P i).map Prod.fst).p b : ℝ) *
            FDist.tv ((P i).condFst b) ((Q i).condFst b) := by
          rfl
      _ =
        ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) *
            FDist.tv ((P i).condFst b) ((Q i).condFst b) := by
          rw [hbase]
      _ =
        ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) *
            FDist.tv
              (μ.map fun rv =>
                (edgeRaoTargetEdge (E := E) i.1 rv,
                  G.edgeRaoPaperARMinusVar n σ S i.1 rv))
              ((Q i).condFst b) := by
          apply Finset.sum_congr rfl
          intro b _hb
          have htrue :=
            G.edgeRaoConditionedSource_branchPaperARMinus_true_condFst_eq
              n σ S hS i.1 b
          rw [show
            (P i).condFst b =
              μ.map fun rv =>
                (edgeRaoTargetEdge (E := E) i.1 rv,
                  G.edgeRaoPaperARMinusVar n σ S i.1 rv) by
              simpa [μ, P] using htrue]
  calc
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv
          (μ.map fun rv =>
            (edgeRaoTargetEdge (E := E) i.1 rv,
              G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          ((Q i).condFst b)) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I,
        FDist.fiberTv ((P i).map Prod.fst) (fun b => (P i).condFst b)
          (fun b => (Q i).condFst b)) /
          (Fintype.card I : ℝ)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _hi
        exact (hpoint i).symm
    _ ≤ 4 * β := hfiber

/-- Claim 30 averaged over `V_i`, after replacing `E_i` by the endpoint revealed when `V_i = b`,
with constant `4β` (the sharp form of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_targetEndpoint_branchWeightedTv_le`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_targetEndpoint_branchWeightedTv_le_four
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
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let endpoint : Bool → E → X ⊕ Y :=
      fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv
          (μ.map fun rv =>
            (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
              G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) ≤
      4 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let endpoint : Bool → E → X ⊕ Y :=
    fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  let fullTv : I → Bool → ℝ := fun i b =>
    FDist.tv
      (μ.map fun rv =>
        (edgeRaoTargetEdge (E := E) i.1 rv,
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
      ((Q i).condFst b)
  let endpointTv : I → Bool → ℝ := fun i b =>
    FDist.tv
      (μ.map fun rv =>
        (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
          G.edgeRaoPaperARMinusVar n σ S i.1 rv))
      (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))
  have hfull :
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * fullTv i b) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    simpa [μ, Xvar, I, endpoint, Q, fullTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_true_branchWeightedTv_le_four
        n σ S hβ hsmall hS hsize hdense
  have hpoint : ∀ i : I, ∀ b : Bool, endpointTv i b ≤ fullTv i b := by
    intro i b
    let φ : E × ((Fin n → Option A) × EdgeRaoR G n) →
        (X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n) :=
      fun z => (endpoint b z.1, z.2)
    have hP :
        (μ.map fun rv =>
          (edgeRaoTargetEdge (E := E) i.1 rv,
            G.edgeRaoPaperARMinusVar n σ S i.1 rv)).map φ =
          μ.map fun rv =>
            (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
              G.edgeRaoPaperARMinusVar n σ S i.1 rv) := by
      dsimp [φ]
      rw [FDist.map_map]
    have hQ :
        ((Q i).condFst b).map φ =
          ((Q i).condFst b).map fun z => (endpoint b z.1, z.2) := by
      rfl
    calc
      endpointTv i b =
          FDist.tv
            ((μ.map fun rv =>
              (edgeRaoTargetEdge (E := E) i.1 rv,
                G.edgeRaoPaperARMinusVar n σ S i.1 rv)).map φ)
            (((Q i).condFst b).map φ) := by
          dsimp [endpointTv]
          rw [hP, hQ]
      _ ≤ fullTv i b := by
          dsimp [fullTv]
          exact
            FDist.tv_map_le
              (μ.map fun rv =>
                (edgeRaoTargetEdge (E := E) i.1 rv,
                  G.edgeRaoPaperARMinusVar n σ S i.1 rv))
              ((Q i).condFst b) φ
  have hsum :
      (∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * endpointTv i b) ≤
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * fullTv i b := by
    exact Finset.sum_le_sum (by
      intro i _hi
      exact Finset.sum_le_sum (by
        intro b _hb
        exact mul_le_mul_of_nonneg_left (hpoint i b) (NNReal.coe_nonneg _)))
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv
          (μ.map fun rv =>
            (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
              G.edgeRaoPaperARMinusVar n σ S i.1 rv))
          (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * endpointTv i b) /
          (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * fullTv i b) /
          (Fintype.card I : ℝ)) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ ≤ 4 * β := hfull

/-- Claim 30 averaged over `V_i`, in endpoint form with the endpoint drawn from the unconditioned
game law `q`, with constant `5β`. By the triangle inequality it is the `4β` of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_targetEndpoint_branchWeightedTv_le_four`
plus the term `β` of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseReplacement_branchWeightedTv_le`
for replacing the true endpoint law by its law under `q`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseProduct_branchWeightedTv_le_five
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
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let endpoint : Bool → E → X ⊕ Y :=
      fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
      fun i b =>
        let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
          fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
        let Paper : ((Fin n → E) × (Fin n → Bool)) →
            (Fin n → Option A) × EdgeRaoR G n :=
          fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
        let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
          fun t => FDist.condLawGiven μ EndpointVar Paper t
        (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv (Pbase i b)
          (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) ≤
      5 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let endpoint : Bool → E → X ⊕ Y :=
    fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b =>
      let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
        fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
      let Paper : ((Fin n → E) × (Fin n → Bool)) →
          (Fin n → Option A) × EdgeRaoR G n :=
        fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
      let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
        fun t => FDist.condLawGiven μ EndpointVar Paper t
      (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
  let Ptrue : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b =>
      μ.map fun rv =>
        (endpoint b (edgeRaoTargetEdge (E := E) i.1 rv),
          G.edgeRaoPaperARMinusVar n σ S i.1 rv)
  let Qend : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b => ((Q i).condFst b).map fun z => (endpoint b z.1, z.2)
  let baseTv : I → Bool → ℝ := fun i b => FDist.tv (Pbase i b) (Ptrue i b)
  let endpointTv : I → Bool → ℝ := fun i b => FDist.tv (Ptrue i b) (Qend i b)
  let totalTv : I → Bool → ℝ := fun i b => FDist.tv (Pbase i b) (Qend i b)
  have hbase :
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * baseTv i b) /
          (Fintype.card I : ℝ)) ≤ β := by
    simpa [μ, I, endpoint, Pbase, Ptrue, baseTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseReplacement_branchWeightedTv_le
        n σ S hβ hS hdense
  have hbranch :
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * endpointTv i b) /
          (Fintype.card I : ℝ)) ≤
        4 * β := by
    simpa [μ, Xvar, I, endpoint, Q, Ptrue, Qend, endpointTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_targetEndpoint_branchWeightedTv_le_four
        n σ S hβ hsmall hS hsize hdense
  have hpoint : ∀ i : I, ∀ b : Bool, totalTv i b ≤ baseTv i b + endpointTv i b := by
    intro i b
    exact FDist.tv_triangle (Pbase i b) (Ptrue i b) (Qend i b)
  have hsum :
      (∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * totalTv i b) ≤
        (∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * baseTv i b) +
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * endpointTv i b := by
    calc
      (∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * totalTv i b)
          ≤
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * (baseTv i b + endpointTv i b) := by
          exact Finset.sum_le_sum (by
            intro i _hi
            exact Finset.sum_le_sum (by
              intro b _hb
              exact mul_le_mul_of_nonneg_left (hpoint i b) (NNReal.coe_nonneg _)))
      _ =
        (∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * baseTv i b) +
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * endpointTv i b := by
          simp [mul_add, Finset.sum_add_distrib]
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I, ∑ b : Bool,
      (edgeRaoFairBool.p b : ℝ) *
        FDist.tv (Pbase i b)
          (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * totalTv i b) /
          (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      (((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * baseTv i b) +
        ∑ i : I, ∑ b : Bool,
          (edgeRaoFairBool.p b : ℝ) * endpointTv i b) /
          (Fintype.card I : ℝ)) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ =
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * baseTv i b) /
          (Fintype.card I : ℝ)) +
      ((∑ i : I, ∑ b : Bool,
        (edgeRaoFairBool.p b : ℝ) * endpointTv i b) /
          (Fintype.card I : ℝ)) := by
        ring
    _ ≤ β + 4 * β := by
        exact add_le_add hbase hbranch
    _ = 5 * β := by
        ring

/-- Claim 30 for one value `V_i = b`, in endpoint form with the endpoint drawn from `q`, with
constant `10β`: twice the `5β` of the version averaged over `V_i` (the sharp form of
`avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseProduct_fixedBranchTv_le`). -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseProduct_fixedBranchTv_le_ten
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
        G.rawWinsOnProb n σ S)
    (b : Bool) :
    letI : Nonempty E := G.edgeRaoEdgeNonempty
    letI : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
      ⟨(fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none })⟩
    letI : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
      ⟨(G.edgeRaoDefaultEdge,
        (fun _ => none,
          { mask := fun _ => false
            edge := fun _ => none
            side := fun _ => none }))⟩
    let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
      G.edgeRaoConditionedSource n σ S hS
    let Xvar : ((Fin n → E) × (Fin n → Bool)) →
        EdgeRaoFullR G n × (Fin n → Option A) :=
      fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
    let I : Type := edgeRaoOutsideIndex S
    let endpoint : Bool → E → X ⊕ Y :=
      fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
    let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
      (μ.map Xvar).bind fun x =>
        (((G.q.prod edgeRaoFairBool).map fun ev =>
          (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
            (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
              ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
                (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
    let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
      fun i b =>
        let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
          fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
        let Paper : ((Fin n → E) × (Fin n → Bool)) →
            (Fin n → Option A) × EdgeRaoR G n :=
          fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
        let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
          fun t => FDist.condLawGiven μ EndpointVar Paper t
        (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
    ((∑ i : I,
      FDist.tv (Pbase i b)
        (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) ≤
      10 * β := by
  classical
  let : Nonempty E := G.edgeRaoEdgeNonempty
  let : Nonempty ((Fin n → Option A) × EdgeRaoR G n) :=
    ⟨(fun _ => none,
      { mask := fun _ => false
        edge := fun _ => none
        side := fun _ => none })⟩
  let : Nonempty (E × ((Fin n → Option A) × EdgeRaoR G n)) :=
    ⟨(G.edgeRaoDefaultEdge,
      (fun _ => none,
        { mask := fun _ => false
          edge := fun _ => none
          side := fun _ => none }))⟩
  let μ : FDist ((Fin n → E) × (Fin n → Bool)) :=
    G.edgeRaoConditionedSource n σ S hS
  let Xvar : ((Fin n → E) × (Fin n → Bool)) →
      EdgeRaoFullR G n × (Fin n → Option A) :=
    fun rv => (G.edgeRaoFullR n S rv.1 rv.2, G.edgeRaoSelectedAlice n σ S rv)
  let I : Type := edgeRaoOutsideIndex S
  let endpoint : Bool → E → X ⊕ Y :=
    fun b e => if b then Sum.inl (G.left e) else Sum.inr (G.right e)
  let Q : I → FDist (Bool × (E × ((Fin n → Option A) × EdgeRaoR G n))) := fun i =>
    (μ.map Xvar).bind fun x =>
      (((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoFullCoordPublic S i.1 ev, ev.1)).condFst
          (G.edgeRaoFullCoordPublicOfPublic x.1 i.1)).map fun e =>
            ((G.edgeRaoARMinusOfFullPublic S i.1 x).2.mask i.1,
              (e, G.edgeRaoPaperARMinusOfFullPublic S i.1 x))
  let Pbase : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b =>
      let EndpointVar : ((Fin n → E) × (Fin n → Bool)) → X ⊕ Y :=
        fun rv => endpoint b (edgeRaoTargetEdge (E := E) i.1 rv)
      let Paper : ((Fin n → E) × (Fin n → Bool)) →
          (Fin n → Option A) × EdgeRaoR G n :=
        fun rv => G.edgeRaoPaperARMinusVar n σ S i.1 rv
      let K : X ⊕ Y → FDist ((Fin n → Option A) × EdgeRaoR G n) :=
        fun t => FDist.condLawGiven μ EndpointVar Paper t
      (G.q.map (endpoint b)).bind fun t => (K t).map fun ζ => (t, ζ)
  let Qend : I → Bool → FDist ((X ⊕ Y) × ((Fin n → Option A) × EdgeRaoR G n)) :=
    fun i b => ((Q i).condFst b).map fun z => (endpoint b z.1, z.2)
  let totalTv : I → Bool → ℝ := fun i b => FDist.tv (Pbase i b) (Qend i b)
  have hweighted :
      ((∑ i : I, ∑ c : Bool,
        (edgeRaoFairBool.p c : ℝ) * totalTv i c) /
          (Fintype.card I : ℝ)) ≤
        5 * β := by
    simpa [μ, Xvar, I, endpoint, Q, Pbase, Qend, totalTv] using
      G.avgOutside_edgeRaoConditionedSource_branchPaperARMinus_endpointBaseProduct_branchWeightedTv_le_five
        n σ S hβ hsmall hS hsize hdense
  have hsum :
      (∑ i : I, totalTv i b) ≤
        2 * ∑ i : I, ∑ c : Bool, (edgeRaoFairBool.p c : ℝ) * totalTv i c :=
    sum_fixedBool_le_two_sum_edgeRaoFairBool totalTv b (by
      intro i c
      exact FDist.tv_nonneg (Pbase i c) (Qend i c))
  have hcard_nonneg : 0 ≤ (Fintype.card I : ℝ) := by
    positivity
  calc
    ((∑ i : I,
      FDist.tv (Pbase i b)
        (((Q i).condFst b).map fun z => (endpoint b z.1, z.2))) /
        (Fintype.card I : ℝ)) =
      ((∑ i : I, totalTv i b) / (Fintype.card I : ℝ)) := by
        rfl
    _ ≤
      (2 * (∑ i : I, ∑ c : Bool,
        (edgeRaoFairBool.p c : ℝ) * totalTv i c)) /
          (Fintype.card I : ℝ) := by
        exact div_le_div_of_nonneg_right hsum hcard_nonneg
    _ =
      2 *
        (((∑ i : I, ∑ c : Bool,
          (edgeRaoFairBool.p c : ℝ) * totalTv i c)) /
            (Fintype.card I : ℝ)) := by
        ring
    _ ≤ 2 * (5 * β) := by
        exact mul_le_mul_of_nonneg_left hweighted (by norm_num)
    _ = 10 * β := by
        ring

end

end

end Games.Rao
