import Games.Rao.Edge.SmallSupport

/-!
# Corollary 27 under `W_S` with the heavy part discarded

This file proves the first step of Claim 30 in the proof of Lemma 28 of Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*. Let `H` be the Alice-heavy event
`edgeRaoFullAliceHeavy` at threshold `5β² Pr[W_S]` (Alice's answers on `S` have probability at
least `5β² Pr[W_S]` given the full public variable `R`), and call a value of `(R, A)` heavy when
its fiber meets `W_S ∧ H`. Given, for every heavy fiber `x = (R, A)`, a bound
`√(|[n] \ S| · log₂(1 / m(x)))` on the summed total variation (TV) distances between two coordinate
kernels `K x i` and `L x i` (`m(x)` the `W_S ∧ H` mass of the fiber), the averaged TV distance under
the posterior of `(R, A)` given `W_S` is at most `13β`: the Corollary 27 transfer from `W_S ∧ H`
gives `12β + 2 Pr[¬H | W_S]`, and `Pr[¬H | W_S] ≤ 5β²`. The second theorem states the same bound
with the posterior written as the source conditioned on `W_S` (`edgeRaoConditionedSource`).
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Probability.FDist

/-- If, inside `W`, the fiber `Fine = f` forces `H`, then the conditional law of `Zvar` given
`Fine = f` is the same under `μ` conditioned on `W` and under `μ` conditioned on `W ∧ H`.

This is used when Rao's heavy event is determined by the value of `(R, A)`. -/
theorem _root_.Probability.FDist.condLawGiven_cond_eq_cond_subcondition_of_forces_event
    {Ω F Z : Type*} [Fintype Ω] [Fintype F] [Fintype Z]
    [DecidableEq F] [DecidableEq Z] [Nonempty Z]
    (μ : FDist Ω)
    (W H : Ω → Prop) [DecidablePred W] [DecidablePred H]
    (Fine : Ω → F) (Zvar : Ω → Z) (f : F)
    (hW : μ.probNNReal W ≠ 0)
    (hWH : μ.probNNReal (fun ω => W ω ∧ H ω) ≠ 0)
    (hforce : ∀ ω, W ω → Fine ω = f → H ω)
    (hfH : (((μ.cond (fun ω => W ω ∧ H ω) hWH).map Fine).p f ≠ 0)) :
    FDist.condLawGiven (μ.cond W hW) Fine Zvar f =
      FDist.condLawGiven (μ.cond (fun ω => W ω ∧ H ω) hWH) Fine Zvar f := by
  classical
  let μW : FDist Ω := μ.cond W hW
  let μH : FDist Ω := μ.cond (fun ω => W ω ∧ H ω) hWH
  have hiff_fine : ∀ ω, W ω ∧ Fine ω = f ↔ (W ω ∧ H ω) ∧ Fine ω = f := by
    intro ω
    constructor
    · intro h
      exact ⟨⟨h.1, hforce ω h.1 h.2⟩, h.2⟩
    · intro h
      exact ⟨h.1.1, h.2⟩
  have hiff_pair : ∀ z, ∀ ω,
      W ω ∧ (Fine ω, Zvar ω) = (f, z) ↔
        (W ω ∧ H ω) ∧ (Fine ω, Zvar ω) = (f, z) := by
    intro z ω
    constructor
    · intro h
      have hf : Fine ω = f := (Prod.ext_iff.mp h.2).1
      exact ⟨⟨h.1, hforce ω h.1 hf⟩, h.2⟩
    · intro h
      exact ⟨h.1.1, h.2⟩
  have hfW : ((μ.cond W hW).map Fine).p f ≠ 0 := by
    by_contra hzero
    have hnumW_zero : μ.probNNReal (fun ω => W ω ∧ Fine ω = f) = 0 := by
      by_contra hnum
      have hfW_ne : ((μ.cond W hW).map Fine).p f ≠ 0 := by
        rw [FDist.cond_map_apply μ W hW Fine f]
        exact div_ne_zero hnum hW
      exact hfW_ne hzero
    have hnumH_zero : μ.probNNReal (fun ω => (W ω ∧ H ω) ∧ Fine ω = f) = 0 := by
      by_contra hnumH
      have hnumW : μ.probNNReal (fun ω => W ω ∧ Fine ω = f) ≠ 0 := by
        exact FDist.probNNReal_ne_zero_of_mono μ
          (fun ω => (W ω ∧ H ω) ∧ Fine ω = f)
          (fun ω => W ω ∧ Fine ω = f)
          (fun ω hω => ⟨hω.1.1, hω.2⟩)
          hnumH
      exact hnumW hnumW_zero
    apply hfH
    rw [FDist.cond_map_apply μ (fun ω => W ω ∧ H ω) hWH Fine f]
    simp [hnumH_zero]
  apply FDist.ext
  intro z
  let JW : FDist (F × Z) := μW.map fun ω => (Fine ω, Zvar ω)
  let JH : FDist (F × Z) := μH.map fun ω => (Fine ω, Zvar ω)
  have hJWfst : (JW.map Prod.fst).p f ≠ 0 := by
    simpa [JW, μW, FDist.map_map] using hfW
  have hJHfst : (JH.map Prod.fst).p f ≠ 0 := by
    simpa [JH, μH, FDist.map_map] using hfH
  have hpairW :
      JW.p (f, z) =
        μ.probNNReal (fun ω => W ω ∧ (Fine ω, Zvar ω) = (f, z)) /
          μ.probNNReal W := by
    dsimp [JW, μW]
    exact FDist.cond_map_apply μ W hW (fun ω => (Fine ω, Zvar ω)) (f, z)
  have hpairH :
      JH.p (f, z) =
        μ.probNNReal (fun ω => (W ω ∧ H ω) ∧ (Fine ω, Zvar ω) = (f, z)) /
          μ.probNNReal (fun ω => W ω ∧ H ω) := by
    dsimp [JH, μH]
    exact FDist.cond_map_apply μ (fun ω => W ω ∧ H ω) hWH
      (fun ω => (Fine ω, Zvar ω)) (f, z)
  have hfineW :
      (JW.map Prod.fst).p f =
        μ.probNNReal (fun ω => W ω ∧ Fine ω = f) / μ.probNNReal W := by
    dsimp [JW, μW]
    rw [FDist.map_map]
    exact FDist.cond_map_apply μ W hW Fine f
  have hfineH :
      (JH.map Prod.fst).p f =
        μ.probNNReal (fun ω => (W ω ∧ H ω) ∧ Fine ω = f) /
          μ.probNNReal (fun ω => W ω ∧ H ω) := by
    dsimp [JH, μH]
    rw [FDist.map_map]
    exact FDist.cond_map_apply μ (fun ω => W ω ∧ H ω) hWH Fine f
  have hnum_pair :
      μ.probNNReal (fun ω => W ω ∧ (Fine ω, Zvar ω) = (f, z)) =
        μ.probNNReal (fun ω => (W ω ∧ H ω) ∧ (Fine ω, Zvar ω) = (f, z)) := by
    exact μ.probNNReal_congr (hiff_pair z)
  have hnum_fine :
      μ.probNNReal (fun ω => W ω ∧ Fine ω = f) =
        μ.probNNReal (fun ω => (W ω ∧ H ω) ∧ Fine ω = f) := by
    exact μ.probNNReal_congr hiff_fine
  rw [condLawGiven, condLawGiven]
  rw [FDist.condFst_apply_of_marginal_ne_zero JW f hJWfst z]
  rw [FDist.condFst_apply_of_marginal_ne_zero JH f hJHfst z]
  apply NNReal.coe_injective
  rw [hpairW, hpairH, hfineW, hfineH, hnum_pair, hnum_fine]
  simp only [NNReal.coe_div]
  have hden_fine :
      μ.probNNReal (fun ω => (W ω ∧ H ω) ∧ Fine ω = f) ≠ 0 := by
    intro hzero
    apply hfH
    rw [FDist.cond_map_apply μ (fun ω => W ω ∧ H ω) hWH Fine f]
    simp [hzero]
  field_simp [show (μ.probNNReal W : ℝ) ≠ 0 by exact_mod_cast hW,
    show (μ.probNNReal (fun ω => W ω ∧ H ω) : ℝ) ≠ 0 by exact_mod_cast hWH,
    show (μ.probNNReal (fun ω => (W ω ∧ H ω) ∧ Fine ω = f) : ℝ) ≠ 0 by
      exact_mod_cast hden_fine]

end

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The coordinates outside `S`, as a subtype of `Fin n`. -/
abbrev _root_.Games.EdgeProjectionGame.edgeRaoOutsideIndex {n : ℕ} (S : Finset (Fin n)) : Type _ :=
  {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S}

/-- The values `x = (R, A)` (full public variable and Alice's answers on `S`) whose fiber has
nonzero mass in the event `W_S ∧ H`, where `H` is the Alice-heavy event at threshold
`5β² Pr[W_S]`. -/
abbrev _root_.Games.EdgeProjectionGame.edgeRaoFullAliceHeavyPublicFiber
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (β : ℝ) : Type _ :=
  {x : EdgeRaoFullR G n × (Fin n → Option A) //
    G.edgeRaoFullAliceHeavyEventFiberMass n σ S
        (5 * β ^ 2 * G.rawWinsOnProb n σ S) x.1 x.2 ≠ 0}

/-- Corollary 27 under `W_S`, with the heavy-discard term absorbed. Assume `0 < β < 1/18` and the
hypotheses of Lemma 17. Let `K`, `L` be coordinate kernels on the heavy fibers, agreeing with
`Kfull`, `Lfull` there, such that for every heavy fiber `x` the sum over `i ∉ S` of
`tv(K x i, L x i)` is at most `√(|[n] \ S| · log₂(1 / m(x)))`, where `m(x)` is the `W_S ∧ H` mass
of the fiber. Then, with `x` drawn from the posterior of `(R, A)` given `W_S`, the average over
`i ∉ S` of the TV distance between `(x, Kfull x i)` and `(x, Lfull x i)` is at most `13β`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber_clean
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
      13 * β := by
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
  have hmain :
      ((∑ i : I,
        FDist.tv
          (postW.bind fun x => (Kfull x i).map fun a => (x, a))
          (postW.bind fun x => (Lfull x i).map fun a => (x, a))) /
          (Fintype.card I : ℝ)) ≤
        12 * β + 2 * (1 - FDist.publicFiberEventMass η mH /
          FDist.publicFiberEventMass η mW) := by
    simpa [η, mW, mH, postW, I, edgeRaoOutsideIndex,
      edgeRaoFullAliceHeavyPublicFiber, edgeRaoFullAliceHeavyEventFiberMass,
      edgeRaoFullAliceRawEventFiberMass] using
      G.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber
        n σ S hβ hsmall hS hsize hdense hW
        (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
        hK hL hfiber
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
      12 * β + 2 * (1 - FDist.publicFiberEventMass η mH /
        FDist.publicFiberEventMass η mW) := hmain
    _ ≤ 12 * β + 2 * (5 * β ^ 2) := by
          nlinarith
    _ ≤ 13 * β := by
          nlinarith [hβ, hsmall]

/-- `edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber_clean` with the
posterior of `(R, A)` given `W_S` written as the image of the source conditioned on winning `S`
(`edgeRaoConditionedSource`) under `(R, A)`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoConditionedSource_full_kernel_tv_avg_le_of_subevent_fiber_clean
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
      13 * β := by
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
        13 * β := by
    simpa [η, mW, postW, I] using
      G.edgeRaoFullAlice_publicFiber_full_kernel_tv_avg_le_of_subevent_fiber_clean
        n σ S hβ hsmall hS hsize hdense hW
        (K := K) (L := L) (Kfull := Kfull) (Lfull := Lfull)
        hK hL hfiber
  have hpost : postW = μ.map Xvar := by
    simpa [η, mW, postW, μ, Xvar] using
      G.edgeRaoFullAliceRaw_publicFiberPosteriorFull_eq_conditioned_map n σ S hS hW
  rw [hpost] at hclean
  simpa [μ, Xvar, I] using hclean

end

end

end Games.Rao
