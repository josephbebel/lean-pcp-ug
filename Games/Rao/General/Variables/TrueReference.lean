import Probability.FDist.Prod
import Games.Rao.General.ARMinus.Sampling

/-!
# The Rao sample given the full target question pair

This file proves one half of the exact completion identity for the general Rao construction: when
the target question pair `(X_i, Y_i) = xy` is fixed, sampling Rao's auxiliary sample given `xy`
(`generalRaoSampleGivenCoordPair`) and overwriting the target coordinate of both views with `xy`
reproduces the law of the question vectors conditioned on winning `S` and on `(X_i, Y_i) = xy`.
Averaging over `xy` gives the conditioned coordinate-view law `conditionedCoordinateViews`. The
other half, identifying the product of Alice's and Bob's completion kernels with this law, is
`generalRaoARMinus_productCompletion_eq_trueReferenceViews_of_pos`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Probability.FDist

variable {α β : Type*}
variable [Fintype α] [Fintype β]

/-- Pushforwards along maps that agree on every positive atom are equal. -/
theorem _root_.Probability.FDist.map_congr_of_pos
    (μ : FDist α) (f g : α → β)
    (h : ∀ a, μ.p a ≠ 0 → f a = g a) :
    μ.map f = μ.map g := by
  classical
  ext b
  rw [FDist.map_apply, FDist.map_apply]
  unfold probNNReal
  exact_mod_cast Finset.sum_congr rfl (by
    intro a _ha
    by_cases hμ : μ.p a = 0
    · by_cases hf : f a = b <;> by_cases hg : g a = b <;> simp [hf, hg, hμ]
    · change (if f a = b then μ.p a else 0) = if g a = b then μ.p a else 0
      rw [h a hμ])

/-- Two finite kernels give the same bind if they agree on every positive source atom. -/
theorem _root_.Probability.FDist.bind_congr_of_pos_kernel
    {γ : Type*} [Fintype γ]
    (μ : FDist α) (κ η : α → FDist γ)
    (h : ∀ a, μ.p a ≠ 0 → κ a = η a) :
    μ.bind κ = μ.bind η := by
  classical
  ext c
  rw [FDist.bind_apply, FDist.bind_apply]
  exact_mod_cast Finset.sum_congr rfl (by
    intro a _ha
    by_cases hμ : μ.p a = 0
    · simp [hμ]
    · rw [h a hμ])

end

section
open Probability Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- If `(X_j, Y_j) = xy` has positive mass under the question law conditioned on winning `S`, then
every positive atom `q` of that law further conditioned on `(X_j, Y_j) = xy` satisfies
`q j = xy`. -/
theorem _root_.Games.Game.conditionedRawQuestionsGivenCoordPair_pos_coord_eq
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (xy : X × Y)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy ≠ 0)
    {q : Fin n → X × Y}
    (hq : (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).p q ≠ 0) :
    q j = xy := by
  classical
  have hQ : Nonempty (Fin n → X × Y) :=
    FDist.nonempty_of_fdist (G.conditionedQuestionsOnWins n σ S hS)
  let : Nonempty (Fin n → X × Y) := hQ
  let J := G.conditionedRawQuestionsWithCoordPair n σ S hS j
  have hJxy : (J.map Prod.fst).p xy ≠ 0 := by
    have hmap := G.conditionedRawQuestionsWithCoordPair_map_coord n σ S hS j
    change (J.map Prod.fst).p xy ≠ 0
    rw [show J.map Prod.fst =
        (G.conditionedQuestionsOnWins n σ S hS).map (fun q => q j) by
          simpa [J] using hmap]
    exact hxy
  have hJq : J.p (xy, q) ≠ 0 := by
    unfold conditionedRawQuestionsGivenCoordPair at hq
    rw [FDist.condFst_apply_of_marginal_ne_zero J xy hJxy q] at hq
    intro hzero
    rw [hzero] at hq
    simp at hq
  by_contra hneq
  have hzero : J.p (xy, q) = 0 := by
    dsimp [J]
    unfold conditionedRawQuestionsWithCoordPair
    rw [FDist.map_apply]
    unfold FDist.probNNReal
    rw [Finset.sum_eq_zero]
    intro q' _hq'
    have hpair : (q' j, q') ≠ (xy, q) := by
      intro hp
      have hq'eq : q' = q := (Prod.ext_iff.mp hp).2
      subst q'
      exact hneq (Prod.ext_iff.mp hp).1
    simp [hpair]
  exact hJq hzero

omit [DecidableEq X] [DecidableEq Y] in
/-- If `(X_j, Y_j) = xy` has positive mass, the Rao sample law given `xy`, followed by
overwriting the target coordinate of both views with `xy`, equals the law of the question vectors
conditioned on winning `S` and on `(X_j, Y_j) = xy`. -/
theorem _root_.Games.Game.generalRaoSampleGivenCoordPair_sameSampleViews_eq_rawKernel_of_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (xy : X × Y)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy ≠ 0) :
    (G.generalRaoSampleGivenCoordPair n σ S hS j xy).map
        (fun ω =>
          ((xy.1, G.generalRaoPhi n j xy.1 ω),
            (xy.2, G.generalRaoPsi n j xy.2 ω))) =
      (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).map
        (fun q => ((xy.1, qx q), (xy.2, qy q))) := by
  classical
  let Q := G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy
  let M := FDist.iid generalRaoFairBool n
  rw [show G.generalRaoSampleGivenCoordPair n σ S hS j xy =
      (Q.prod M).map (fun qv => G.generalRaoSample n σ S j qv.1 qv.2) by
        rfl]
  rw [FDist.map_map]
  have hmap :
      (Q.prod M).map
          (fun qv =>
            ((xy.1,
                G.generalRaoPhi n j xy.1 (G.generalRaoSample n σ S j qv.1 qv.2)),
              (xy.2,
                G.generalRaoPsi n j xy.2 (G.generalRaoSample n σ S j qv.1 qv.2)))) =
        (Q.prod M).map fun qv => ((xy.1, qx qv.1), (xy.2, qy qv.1)) := by
    refine FDist.map_congr_of_pos (Q.prod M) _ _ ?_
    intro qv hqv
    have hq : Q.p qv.1 ≠ 0 := by
      intro hzero
      rw [FDist.prod_apply, hzero, zero_mul] at hqv
      exact hqv rfl
    have hcoord :
        qv.1 j = xy :=
      G.conditionedRawQuestionsGivenCoordPair_pos_coord_eq n σ S hS j xy hxy hq
    have hx : qx qv.1 j = xy.1 := by
      exact congrArg Prod.fst hcoord
    have hy : qy qv.1 j = xy.2 := by
      exact congrArg Prod.snd hcoord
    have hphi :
        G.generalRaoPhi n j xy.1 (G.generalRaoSample n σ S j qv.1 qv.2) =
          qx qv.1 := by
      rw [← hx]
      exact G.generalRaoPhi_sample_left n σ S j qv.1 qv.2
    have hpsi :
        G.generalRaoPsi n j xy.2 (G.generalRaoSample n σ S j qv.1 qv.2) =
          qy qv.1 := by
      rw [← hy]
      exact G.generalRaoPsi_sample_right n σ S j qv.1 qv.2
    simp [hphi, hpsi]
  rw [hmap]
  exact FDist.prod_map_fst_fn Q M (fun q => ((xy.1, qx q), (xy.2, qy q)))

omit [DecidableEq X] [DecidableEq Y] in
/-- Disintegrating the conditioned question law over the target coordinate `(X_j, Y_j)` and
reassembling gives the conditioned coordinate-view law `conditionedCoordinateViews`. -/
theorem _root_.Games.Game.conditionedRawQuestionsGivenCoordPair_sameSampleOutput_eq_views
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).bind
        (fun xy =>
          (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).map
            fun q => ((xy.1, qx q), (xy.2, qy q))) =
      G.conditionedCoordinateViews n σ S hS j := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let J := G.conditionedRawQuestionsWithCoordPair n σ S hS j
  let pack : (X × Y) × (Fin n → X × Y) →
      (X × (Fin n → X)) × (Y × (Fin n → Y)) :=
    fun z => ((z.1.1, qx z.2), (z.1.2, qy z.2))
  have hJ := G.conditionedRawQuestionsWithCoordPair_bind_kernel n σ S hS j
  have hmap := congrArg (fun μ : FDist ((X × Y) × (Fin n → X × Y)) => μ.map pack) hJ
  change
      (Pxy.bind fun xy =>
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).map fun q => (xy, q)).map
          pack =
        J.map pack at hmap
  rw [FDist.map_bind] at hmap
  have hleft :
      Pxy.bind
          (fun xy =>
            ((G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).map fun q =>
              (xy, q)).map pack) =
        Pxy.bind
          (fun xy =>
            (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).map
              fun q => ((xy.1, qx q), (xy.2, qy q))) := by
    congr
    funext xy
    rw [FDist.map_map]
  have hright :
      J.map pack = G.conditionedCoordinateViews n σ S hS j := by
    dsimp [J, pack]
    unfold conditionedRawQuestionsWithCoordPair conditionedCoordinateViews
    rw [FDist.map_map]
    apply FDist.map_congr_of_pos
    intro q _hq
    rfl
  rw [hleft, hright] at hmap
  exact hmap

omit [DecidableEq X] [DecidableEq Y] in
/-- Sampling `(X_j, Y_j) = xy` from the conditioned question law, then the Rao sample given `xy`,
and overwriting the target coordinate of both views with `xy`, gives exactly the conditioned
coordinate-view law `conditionedCoordinateViews`. -/
theorem _root_.Games.Game.generalRaoSampleGivenCoordPair_sameSampleOutput_eq_views
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).bind
        (fun xy =>
          (G.generalRaoSampleGivenCoordPair n σ S hS j xy).map
            fun ω =>
              ((xy.1, G.generalRaoPhi n j xy.1 ω),
                (xy.2, G.generalRaoPsi n j xy.2 ω))) =
      G.conditionedCoordinateViews n σ S hS j := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let Ksample : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.generalRaoSampleGivenCoordPair n σ S hS j xy).map
      fun ω =>
        ((xy.1, G.generalRaoPhi n j xy.1 ω),
          (xy.2, G.generalRaoPsi n j xy.2 ω))
  let Kraw : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).map
      fun q => ((xy.1, qx q), (xy.2, qy q))
  have hbind : Pxy.bind Ksample = Pxy.bind Kraw := by
    refine FDist.bind_congr_of_pos_kernel Pxy Ksample Kraw ?_
    intro xy hxy
    dsimp [Ksample, Kraw]
    exact G.generalRaoSampleGivenCoordPair_sameSampleViews_eq_rawKernel_of_pos
      n σ S hS j xy hxy
  calc
    Pxy.bind Ksample = Pxy.bind Kraw := hbind
    _ = G.conditionedCoordinateViews n σ S hS j :=
          G.conditionedRawQuestionsGivenCoordPair_sameSampleOutput_eq_views n σ S hS j

end

end

end Games.Rao
