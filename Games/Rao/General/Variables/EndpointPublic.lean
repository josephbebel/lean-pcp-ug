import Probability.FDist.ConditionalPair
import Games.Rao.General.Variables.SourceProduct

/-!
# One-endpoint conditioning in the general Rao construction

This file proves the exact fixed-fiber independence step in the proof of Claim 30 of Rao,
*Parallel Repetition in Projection Games and a Concentration Bound*, when one player's target
question is fixed. Write `generalRaoLeftPublicVar` for `(X_i, R_{-i})` and
`generalRaoRightPublicVar` for `(Y_i, R_{-i})`. Once Alice's selected answer tuple `A` is fixed,
the event of winning the selected coordinates depends only on Bob's questions
(`generalRaoBobWinsGivenAliceSelected`). Combined with the conditional independence of the two
question vectors given `(X_i, R_{-i})` (or `(Y_i, R_{-i})`), this identifies the law of the
questions conditioned on winning and on `(X_i, A, R_{-i})` (or `(Y_i, A, R_{-i})`) with the
unconditioned fiber conditioned on the answer and win predicates. The last part of the file shows
that each player's question vector has the same law given `(X_i, Y_i, R_{-i})` as given that
player's target question and `R_{-i}` alone.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

local instance _root_.Games.Game.selectedAliceEndpointEventDecidable
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) :
    DecidablePred fun xs : Fin n → X =>
      generalRaoSelectedAliceFromLeftViews n σ S xs = a := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.bobWinsEndpointEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) (r : GeneralRaoR X Y n) :
    DecidablePred fun ys : Fin n → Y =>
      G.generalRaoBobWinsGivenAliceSelected σ S a r ys := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.generalRaoEndpointSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [Nonempty A] [Nonempty B] in
/-- Given `(X_i, R_{-i}) = c` with positive mass, the repeated Alice and Bob question vectors
of Rao's source are independent. -/
theorem _root_.Games.Game.generalRaoLeft_views_condIndep_givenPublic
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : X × GeneralRaoR X Y n)
    (hc : ((G.generalRaoSource n).map (generalRaoLeftPublicVar S i)).p c ≠ 0) :
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoLeftPublicVar S i rv, (qx rv.1, qy rv.1))).condFst c) =
      ((((G.generalRaoSource n).map fun rv =>
        (generalRaoLeftPublicVar S i rv, qx rv.1)).condFst c).bind fun xs =>
          (((G.generalRaoSource n).map fun rv =>
            (generalRaoLeftPublicVar S i rv, qy rv.1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  let μ : FDist (Fin n → (X × Y) × Bool) :=
    FDist.pi fun _ : Fin n => G.q.prod generalRaoFairBool
  let pack : (Fin n → (X × Y) × Bool) → (Fin n → X × Y) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → X × Y) × (Fin n → Bool)) → X × GeneralRaoR X Y n :=
    generalRaoLeftPublicVar S i
  let Cvec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoLeftCoordPublic S i j (z j)
  let cvec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoLeftCoordPublicOfPublic i c
  let Uvar : (Fin n → (X × Y) × Bool) → Fin n → X := fun z j => (z j).1.1
  let Vvar : (Fin n → (X × Y) × Bool) → Fin n → Y := fun z j => (z j).1.2
  have hsource : G.generalRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.generalRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (generalRaoLeftCoordPublic_eq_public_iff S i c (pack z)).symm
  have hcpack : ((μ.map fun z => Cglob (pack z)).p c ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hc
  have hprob :
      (μ.map Cvec).p cvec = (μ.map fun z => Cglob (pack z)).p c := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hcvec : (μ.map Cvec).p cvec ≠ 0 := by
    rw [hprob]
    exact hcpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Uvar z, Vvar z))).condFst cvec) =
        (((μ.map fun z => (Cvec z, Uvar z)).condFst cvec).bind fun xs =>
          ((μ.map fun z => (Cvec z, Vvar z)).condFst cvec).map fun ys => (xs, ys))) := by
    dsimp [μ, Cvec, Uvar, Vvar]
    exact G.generalRaoLeftCoordPublic_views_condIndep n S i cvec hcvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Uvar z, Vvar z)) c cvec hcpack hiff
  have hU :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Uvar) c cvec hcpack hiff
  have hV :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Vvar) c cvec hcpack hiff
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Uvar z, Vvar z))).condFst c) =
    (((μ.map fun z => (Cglob (pack z), Uvar z)).condFst c).bind fun xs =>
      ((μ.map fun z => (Cglob (pack z), Vvar z)).condFst c).map fun ys => (xs, ys)))
  rw [hjoint, hU, hV]
  exact hvec

omit [Nonempty A] [Nonempty B] in
/-- Given `(Y_i, R_{-i}) = c` with positive mass, the repeated Alice and Bob question vectors
of Rao's source are independent. -/
theorem _root_.Games.Game.generalRaoRight_views_condIndep_givenPublic
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : Y × GeneralRaoR X Y n)
    (hc : ((G.generalRaoSource n).map (generalRaoRightPublicVar S i)).p c ≠ 0) :
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoRightPublicVar S i rv, (qx rv.1, qy rv.1))).condFst c) =
      ((((G.generalRaoSource n).map fun rv =>
        (generalRaoRightPublicVar S i rv, qx rv.1)).condFst c).bind fun xs =>
          (((G.generalRaoSource n).map fun rv =>
            (generalRaoRightPublicVar S i rv, qy rv.1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  let μ : FDist (Fin n → (X × Y) × Bool) :=
    FDist.pi fun _ : Fin n => G.q.prod generalRaoFairBool
  let pack : (Fin n → (X × Y) × Bool) → (Fin n → X × Y) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → X × Y) × (Fin n → Bool)) → Y × GeneralRaoR X Y n :=
    generalRaoRightPublicVar S i
  let Cvec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoRightCoordPublic S i j (z j)
  let cvec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoRightCoordPublicOfPublic i c
  let Uvar : (Fin n → (X × Y) × Bool) → Fin n → X := fun z j => (z j).1.1
  let Vvar : (Fin n → (X × Y) × Bool) → Fin n → Y := fun z j => (z j).1.2
  have hsource : G.generalRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.generalRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (generalRaoRightCoordPublic_eq_public_iff S i c (pack z)).symm
  have hcpack : ((μ.map fun z => Cglob (pack z)).p c ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hc
  have hprob :
      (μ.map Cvec).p cvec = (μ.map fun z => Cglob (pack z)).p c := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hcvec : (μ.map Cvec).p cvec ≠ 0 := by
    rw [hprob]
    exact hcpack
  have hvec :
      (((μ.map fun z => (Cvec z, (Uvar z, Vvar z))).condFst cvec) =
        (((μ.map fun z => (Cvec z, Uvar z)).condFst cvec).bind fun xs =>
          ((μ.map fun z => (Cvec z, Vvar z)).condFst cvec).map fun ys => (xs, ys))) := by
    dsimp [μ, Cvec, Uvar, Vvar]
    exact G.generalRaoRightCoordPublic_views_condIndep n S i cvec hcvec
  have hjoint :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := fun z => (Uvar z, Vvar z)) c cvec hcpack hiff
  have hU :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Uvar) c cvec hcpack hiff
  have hV :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Vvar) c cvec hcpack hiff
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), (Uvar z, Vvar z))).condFst c) =
    (((μ.map fun z => (Cglob (pack z), Uvar z)).condFst c).bind fun xs =>
      ((μ.map fun z => (Cglob (pack z), Vvar z)).condFst c).map fun ys => (xs, ys)))
  rw [hjoint, hU, hV]
  exact hvec

omit [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    [Nonempty A] [Nonempty B] in
/-- For a source point, `(X_i, R_{-i}) = (x, ζ.2)` together with "Alice's selected answers are
`ζ.1`" and the Bob-side win predicate holds if and only if `X_i = x`, `(A, R_{-i}) = ζ` and the
selected coordinates are won. -/
theorem _root_.Games.Game.generalRaoLeftPublic_aliceAnswer_bobWins_iff_left_arMinus_wins
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (x : X) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    generalRaoLeftPublicVar S i rv = (x, ζ.2) ∧
        generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 ∧
        G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) ↔
      qx rv.1 i = x ∧
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ ∧
        G.rawWinsOn n σ S rv.1 := by
  constructor
  · rintro ⟨hc, hA, hB⟩
    have hleft : qx rv.1 i = x := by
      have h := congrArg Prod.fst hc
      simpa [generalRaoLeftPublicVar] using h
    have hr : generalRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hc
      simpa [generalRaoLeftPublicVar] using h
    have hζ : generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ := by
      apply Prod.ext
      · simpa [generalRaoARMinusOfSample, generalRaoSample, selectedAliceAnswers] using hA
      · simpa [generalRaoARMinusOfSample, generalRaoSample] using hr
    have hW : G.rawWinsOn n σ S rv.1 := by
      exact
        (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_arMinus_eq
          σ S i rv.1 rv.2 ζ hζ).mpr hB
    exact ⟨hleft, hζ, hW⟩
  · rintro ⟨hleft, hζ, hW⟩
    have hA : generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 := by
      have h := congrArg Prod.fst hζ
      simpa [generalRaoARMinusOfSample, generalRaoSample, selectedAliceAnswers] using h
    have hr : generalRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hζ
      simpa [generalRaoARMinusOfSample, generalRaoSample] using h
    have hB : G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) := by
      exact
        (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_arMinus_eq
          σ S i rv.1 rv.2 ζ hζ).mp hW
    refine ⟨?_, hA, hB⟩
    apply Prod.ext
    · simpa [generalRaoLeftPublicVar, qx] using hleft
    · simpa [generalRaoLeftPublicVar] using hr

omit [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    [Nonempty A] [Nonempty B] in
/-- For a source point, `(Y_i, R_{-i}) = (y, ζ.2)` together with "Alice's selected answers are
`ζ.1`" and the Bob-side win predicate holds if and only if `Y_i = y`, `(A, R_{-i}) = ζ` and the
selected coordinates are won. -/
theorem _root_.Games.Game.generalRaoRightPublic_aliceAnswer_bobWins_iff_right_arMinus_wins
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (y : Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    generalRaoRightPublicVar S i rv = (y, ζ.2) ∧
        generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 ∧
        G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) ↔
      qy rv.1 i = y ∧
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ ∧
        G.rawWinsOn n σ S rv.1 := by
  constructor
  · rintro ⟨hc, hA, hB⟩
    have hright : qy rv.1 i = y := by
      have h := congrArg Prod.fst hc
      simpa [generalRaoRightPublicVar] using h
    have hr : generalRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hc
      simpa [generalRaoRightPublicVar] using h
    have hζ : generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ := by
      apply Prod.ext
      · simpa [generalRaoARMinusOfSample, generalRaoSample, selectedAliceAnswers] using hA
      · simpa [generalRaoARMinusOfSample, generalRaoSample] using hr
    have hW : G.rawWinsOn n σ S rv.1 := by
      exact
        (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_arMinus_eq
          σ S i rv.1 rv.2 ζ hζ).mpr hB
    exact ⟨hright, hζ, hW⟩
  · rintro ⟨hright, hζ, hW⟩
    have hA : generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 := by
      have h := congrArg Prod.fst hζ
      simpa [generalRaoARMinusOfSample, generalRaoSample, selectedAliceAnswers] using h
    have hr : generalRaoR n S i rv.1 rv.2 = ζ.2 := by
      have h := congrArg Prod.snd hζ
      simpa [generalRaoARMinusOfSample, generalRaoSample] using h
    have hB : G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) := by
      exact
        (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_arMinus_eq
          σ S i rv.1 rv.2 ζ hζ).mp hW
    refine ⟨?_, hA, hB⟩
    apply Prod.ext
    · simpa [generalRaoRightPublicVar, qy] using hright
    · simpa [generalRaoRightPublicVar] using hr

omit [DecidableEq X] [DecidableEq Y] [Nonempty A] [Nonempty B] in
/-- Under the source conditioned on winning the selected coordinates, the law of both question
vectors given `(X_i, A, R_{-i}) = (x, ζ)` equals their unconditioned law given
`(X_i, R_{-i}) = (x, ζ.2)`, further conditioned on Alice's selected answers being `ζ.1` and on the
Bob-side win predicate. -/
theorem _root_.Games.Game.generalRaoLeftPublic_answerBobWins_cond_eq_condLawGiven_left_arMinus
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hc : ((G.generalRaoSource n).map (generalRaoLeftPublicVar S i)).p (x, ζ.2) ≠ 0)
    (hJ :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoLeftPublicVar S i rv, (qx rv.1, qy rv.1))).condFst
          (x, ζ.2)).probNNReal
          (fun views =>
            generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2) ≠ 0)
    (hd :
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
          (by
            rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
            exact hS)).map fun rv =>
        (qx rv.1 i,
          generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))).p
          (x, ζ) ≠ 0) :
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
          (by
            rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
            exact hS))
        (fun rv =>
          (qx rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => (qx rv.1, qy rv.1))
        (x, ζ) =
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoLeftPublicVar S i rv, (qx rv.1, qy rv.1))).condFst
          (x, ζ.2)).cond
          (fun views =>
            generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2) hJ := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) := G.generalRaoSource n
  let W : ((Fin n → X × Y) × (Fin n → Bool)) → Prop :=
    G.generalRaoSourceWinEvent σ S
  let Cvar : ((Fin n → X × Y) × (Fin n → Bool)) → X × GeneralRaoR X Y n :=
    generalRaoLeftPublicVar S i
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) →
      X × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun rv =>
      (qx rv.1 i,
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let Zvar : ((Fin n → X × Y) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => (qx rv.1, qy rv.1)
  let E : (Fin n → X) × (Fin n → Y) → Prop :=
    fun views =>
      generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  have hiff : ∀ rv, Cvar rv = (x, ζ.2) ∧ E (Zvar rv) ↔ W rv ∧ Fine rv = (x, ζ) := by
    intro rv
    have hbase :=
      G.generalRaoLeftPublic_aliceAnswer_bobWins_iff_left_arMinus_wins
        n σ S i x ζ rv
    constructor
    · intro h
      have hp :
          generalRaoLeftPublicVar S i rv = (x, ζ.2) ∧
              generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) := by
        simpa [Cvar, E, Zvar] using h
      rcases hbase.mp hp with ⟨hx, hζ, hWrv⟩
      refine ⟨?_, ?_⟩
      · simpa [W, generalRaoSourceWinEvent] using hWrv
      · dsimp [Fine]
        exact Prod.ext hx hζ
    · intro h
      rcases h with ⟨hWrv, hfine⟩
      have hx : qx rv.1 i = x := by
        simpa [Fine] using congrArg Prod.fst hfine
      have hζ :
          generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ := by
        simpa [Fine] using congrArg Prod.snd hfine
      have hp :
          generalRaoLeftPublicVar S i rv = (x, ζ.2) ∧
              generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) :=
        hbase.mpr ⟨hx, hζ, by simpa [W, generalRaoSourceWinEvent] using hWrv⟩
      simpa [Cvar, E, Zvar] using hp
  have hbridge :=
    FDist.condFst_cond_event_eq_condLawGiven_cond_of_fixedEvent_iff
      μ W Cvar Fine Zvar (x, ζ.2) (x, ζ) E hW hc hJ hd hiff
  exact hbridge.symm

omit [DecidableEq X] [DecidableEq Y] [Nonempty A] [Nonempty B] in
/-- Under the source conditioned on winning the selected coordinates, the law of both question
vectors given `(Y_i, A, R_{-i}) = (y, ζ)` equals their unconditioned law given
`(Y_i, R_{-i}) = (y, ζ.2)`, further conditioned on Alice's selected answers being `ζ.1` and on the
Bob-side win predicate. -/
theorem _root_.Games.Game.generalRaoRightPublic_answerBobWins_cond_eq_condLawGiven_right_arMinus
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hc : ((G.generalRaoSource n).map (generalRaoRightPublicVar S i)).p (y, ζ.2) ≠ 0)
    (hJ :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoRightPublicVar S i rv, (qx rv.1, qy rv.1))).condFst
          (y, ζ.2)).probNNReal
          (fun views =>
            generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2) ≠ 0)
    (hd :
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
          (by
            rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
            exact hS)).map fun rv =>
        (qy rv.1 i,
          generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))).p
          (y, ζ) ≠ 0) :
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
          (by
            rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
            exact hS))
        (fun rv =>
          (qy rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => (qx rv.1, qy rv.1))
        (y, ζ) =
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoRightPublicVar S i rv, (qx rv.1, qy rv.1))).condFst
          (y, ζ.2)).cond
          (fun views =>
            generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2) hJ := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) := G.generalRaoSource n
  let W : ((Fin n → X × Y) × (Fin n → Bool)) → Prop :=
    G.generalRaoSourceWinEvent σ S
  let Cvar : ((Fin n → X × Y) × (Fin n → Bool)) → Y × GeneralRaoR X Y n :=
    generalRaoRightPublicVar S i
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) →
      Y × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun rv =>
      (qy rv.1 i,
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let Zvar : ((Fin n → X × Y) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => (qx rv.1, qy rv.1)
  let E : (Fin n → X) × (Fin n → Y) → Prop :=
    fun views =>
      generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2
  have hW : μ.probNNReal W ≠ 0 := by
    dsimp [μ, W]
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  have hiff : ∀ rv, Cvar rv = (y, ζ.2) ∧ E (Zvar rv) ↔ W rv ∧ Fine rv = (y, ζ) := by
    intro rv
    have hbase :=
      G.generalRaoRightPublic_aliceAnswer_bobWins_iff_right_arMinus_wins
        n σ S i y ζ rv
    constructor
    · intro h
      have hp :
          generalRaoRightPublicVar S i rv = (y, ζ.2) ∧
              generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) := by
        simpa [Cvar, E, Zvar] using h
      rcases hbase.mp hp with ⟨hy, hζ, hWrv⟩
      refine ⟨?_, ?_⟩
      · simpa [W, generalRaoSourceWinEvent] using hWrv
      · dsimp [Fine]
        exact Prod.ext hy hζ
    · intro h
      rcases h with ⟨hWrv, hfine⟩
      have hy : qy rv.1 i = y := by
        simpa [Fine] using congrArg Prod.fst hfine
      have hζ :
          generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ := by
        simpa [Fine] using congrArg Prod.snd hfine
      have hp :
          generalRaoRightPublicVar S i rv = (y, ζ.2) ∧
              generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) :=
        hbase.mpr ⟨hy, hζ, by simpa [W, generalRaoSourceWinEvent] using hWrv⟩
      simpa [Cvar, E, Zvar] using hp
  have hbridge :=
    FDist.condFst_cond_event_eq_condLawGiven_cond_of_fixedEvent_iff
      μ W Cvar Fine Zvar (y, ζ.2) (y, ζ) E hW hc hJ hd hiff
  exact hbridge.symm

omit [DecidableEq X] [DecidableEq Y] [Nonempty A] [Nonempty B] in
/-- Under the source conditioned on winning the selected coordinates, Alice's question vector given
`(X_i, A, R_{-i}) = (x, ζ)` has the unconditioned law of Alice's question vector given
`(X_i, R_{-i}) = (x, ζ.2)`, conditioned on Alice's selected answers being `ζ.1`. -/
theorem _root_.Games.Game.generalRaoLeft_arMinus_leftViews_eq_leftPublicAnswer
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hc : ((G.generalRaoSource n).map (generalRaoLeftPublicVar S i)).p (x, ζ.2) ≠ 0)
    (ha :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoLeftPublicVar S i rv, qx rv.1)).condFst
          (x, ζ.2)).probNNReal
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
    (hb :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoLeftPublicVar S i rv, qy rv.1)).condFst
          (x, ζ.2)).probNNReal
          (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys) ≠ 0)
    (hJ :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoLeftPublicVar S i rv, (qx rv.1, qy rv.1))).condFst
          (x, ζ.2)).probNNReal
          (fun views =>
            generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2) ≠ 0)
    (hd :
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
          (by
            rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
            exact hS)).map fun rv =>
        (qx rv.1 i,
          generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))).p
          (x, ζ) ≠ 0) :
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
          (by
            rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
            exact hS))
        (fun rv =>
          (qx rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => qx rv.1)
        (x, ζ) =
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoLeftPublicVar S i rv, qx rv.1)).condFst
          (x, ζ.2)).cond
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ha := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
      (by
        rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
        exact hS)
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) →
      X × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun rv =>
      (qx rv.1 i,
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let Full : ((Fin n → X × Y) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => (qx rv.1, qy rv.1)
  let L : FDist (Fin n → X) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoLeftPublicVar S i rv, qx rv.1)).condFst (x, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoLeftPublicVar S i rv, qy rv.1)).condFst (x, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoLeftPublicVar S i rv, (qx rv.1, qy rv.1))).condFst (x, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys
  have hbridge :=
    G.generalRaoLeftPublic_answerBobWins_cond_eq_condLawGiven_left_arMinus
      n σ S hS i x ζ hc hJ hd
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.generalRaoLeft_views_condIndep_givenPublic n S i (x, ζ.2) hc
  have hfull :
      FDist.condLawGiven μ Fine Full (x, ζ) =
        (L.cond Aevent ha).prod (R.cond Bevent hb) := by
    rw [hbridge]
    change J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
      (L.cond Aevent ha).prod (R.cond Bevent hb)
    have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
      rw [FDist.probNNReal_prod_event]
      exact mul_ne_zero ha hb
    have hcond :
        J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
          (L.prod R).cond (fun views => Aevent views.1 ∧ Bevent views.2) hp := by
      ext views
      by_cases hviews : Aevent views.1 ∧ Bevent views.2
      · simp [FDist.cond_apply_of_mem, hviews, hprod]
      · simp [FDist.cond_apply_of_not_mem, hviews]
    rw [hcond]
    exact FDist.cond_prod_event L R Aevent Bevent ha hb
  have hleftMap :
      (FDist.condLawGiven μ Fine Full (x, ζ)).map Prod.fst =
        FDist.condLawGiven μ Fine (fun rv => qx rv.1) (x, ζ) := by
    exact FDist.condLawGiven_map_of_fine_pos
      (μ := μ) (Fine := Fine) (Zvar := Full)
      (g := Prod.fst) (f := (x, ζ)) hd
  have hprodMap := congrArg (fun ν : FDist ((Fin n → X) × (Fin n → Y)) =>
    ν.map Prod.fst) hfull
  change
      (FDist.condLawGiven μ Fine Full (x, ζ)).map Prod.fst =
        ((L.cond Aevent ha).prod (R.cond Bevent hb)).map Prod.fst at hprodMap
  rw [hleftMap, FDist.prod_map_fst] at hprodMap
  simpa [μ, Fine, Full, L, Aevent] using hprodMap

omit [DecidableEq X] [DecidableEq Y] [Nonempty A] [Nonempty B] in
/-- Under the source conditioned on winning the selected coordinates, Bob's question vector given
`(Y_i, A, R_{-i}) = (y, ζ)` has the unconditioned law of Bob's question vector given
`(Y_i, R_{-i}) = (y, ζ.2)`, conditioned on the Bob-side win predicate. -/
theorem _root_.Games.Game.generalRaoRight_arMinus_rightViews_eq_rightPublicBobWins
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hc : ((G.generalRaoSource n).map (generalRaoRightPublicVar S i)).p (y, ζ.2) ≠ 0)
    (ha :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoRightPublicVar S i rv, qx rv.1)).condFst
          (y, ζ.2)).probNNReal
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
    (hb :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoRightPublicVar S i rv, qy rv.1)).condFst
          (y, ζ.2)).probNNReal
          (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys) ≠ 0)
    (hJ :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoRightPublicVar S i rv, (qx rv.1, qy rv.1))).condFst
          (y, ζ.2)).probNNReal
          (fun views =>
            generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
              G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2) ≠ 0)
    (hd :
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
          (by
            rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
            exact hS)).map fun rv =>
        (qy rv.1 i,
          generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))).p
          (y, ζ) ≠ 0) :
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
          (by
            rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
            exact hS))
        (fun rv =>
          (qy rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => qy rv.1)
        (y, ζ) =
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoRightPublicVar S i rv, qy rv.1)).condFst
          (y, ζ.2)).cond
          (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys) hb := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
      (by
        rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
        exact hS)
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) →
      Y × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun rv =>
      (qy rv.1 i,
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let Full : ((Fin n → X × Y) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    fun rv => (qx rv.1, qy rv.1)
  let L : FDist (Fin n → X) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoRightPublicVar S i rv, qx rv.1)).condFst (y, ζ.2)
  let R : FDist (Fin n → Y) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoRightPublicVar S i rv, qy rv.1)).condFst (y, ζ.2)
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoRightPublicVar S i rv, (qx rv.1, qy rv.1))).condFst (y, ζ.2)
  let Aevent : (Fin n → X) → Prop :=
    fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys
  have hbridge :=
    G.generalRaoRightPublic_answerBobWins_cond_eq_condLawGiven_right_arMinus
      n σ S hS i y ζ hc hJ hd
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.generalRaoRight_views_condIndep_givenPublic n S i (y, ζ.2) hc
  have hfull :
      FDist.condLawGiven μ Fine Full (y, ζ) =
        (L.cond Aevent ha).prod (R.cond Bevent hb) := by
    rw [hbridge]
    change J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
      (L.cond Aevent ha).prod (R.cond Bevent hb)
    have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
      rw [FDist.probNNReal_prod_event]
      exact mul_ne_zero ha hb
    have hcond :
        J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
          (L.prod R).cond (fun views => Aevent views.1 ∧ Bevent views.2) hp := by
      ext views
      by_cases hviews : Aevent views.1 ∧ Bevent views.2
      · simp [FDist.cond_apply_of_mem, hviews, hprod]
      · simp [FDist.cond_apply_of_not_mem, hviews]
    rw [hcond]
    exact FDist.cond_prod_event L R Aevent Bevent ha hb
  have hrightMap :
      (FDist.condLawGiven μ Fine Full (y, ζ)).map Prod.snd =
        FDist.condLawGiven μ Fine (fun rv => qy rv.1) (y, ζ) := by
    exact FDist.condLawGiven_map_of_fine_pos
      (μ := μ) (Fine := Fine) (Zvar := Full)
      (g := Prod.snd) (f := (y, ζ)) hd
  have hprodMap := congrArg (fun ν : FDist ((Fin n → X) × (Fin n → Y)) =>
    ν.map Prod.snd) hfull
  change
      (FDist.condLawGiven μ Fine Full (y, ζ)).map Prod.snd =
        ((L.cond Aevent ha).prod (R.cond Bevent hb)).map Prod.snd at hprodMap
  rw [hrightMap, FDist.prod_map_snd] at hprodMap
  simpa [μ, Fine, Full, R, Bevent] using hprodMap

omit [Nonempty A] [Nonempty B] [Nonempty Y] in
/-- At one coordinate, Alice's question has the same conditional law given the coordinate data
that records both target questions (`generalRaoPairCoordPublic`) as given the data that records
only Alice's target question (`generalRaoLeftCoordPublic`). -/
theorem _root_.Games.Game.generalRaoPairCoord_left_condFst_eq_leftCoord_left_condFst
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (xy : X × Y) (r : GeneralRaoR X Y n)
    (hpair :
      (((G.q.prod generalRaoFairBool).map (generalRaoPairCoordPublic S i j)).p
        (generalRaoPairCoordPublicOfPublic i (xy, r) j) ≠ 0))
    (hleft :
      (((G.q.prod generalRaoFairBool).map (generalRaoLeftCoordPublic S i j)).p
        (generalRaoLeftCoordPublicOfPublic i (xy.1, r) j) ≠ 0)) :
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoPairCoordPublic S i j qv, qv.1.1)).condFst
        (generalRaoPairCoordPublicOfPublic i (xy, r) j)) =
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoLeftCoordPublic S i j qv, qv.1.1)).condFst
          (generalRaoLeftCoordPublicOfPublic i (xy.1, r) j)) := by
  classical
  by_cases hji : j = i
  · subst j
    have hpairConst :
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoPairCoordPublic S i i qv, qv.1.1)).condFst
            (generalRaoPairCoordPublicOfPublic i (xy, r) i)) =
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoPairCoordPublic S i i qv, xy.1)).condFst
              (generalRaoPairCoordPublicOfPublic i (xy, r) i)) := by
      refine FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoPairCoordPublic S i i)
        (Zvar := fun qv : (X × Y) × Bool => qv.1.1)
        (Zvar' := fun _ : (X × Y) × Bool => xy.1)
        (c := generalRaoPairCoordPublicOfPublic i (xy, r) i)
        hpair ?_
      intro qv hqv
      have htarget := congrArg GeneralRaoCoordPublic.targetLeft hqv
      simp [generalRaoPairCoordPublic, generalRaoPairCoordPublicOfPublic] at htarget
      exact htarget
    have hleftConst :
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoLeftCoordPublic S i i qv, qv.1.1)).condFst
            (generalRaoLeftCoordPublicOfPublic i (xy.1, r) i)) =
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoLeftCoordPublic S i i qv, xy.1)).condFst
              (generalRaoLeftCoordPublicOfPublic i (xy.1, r) i)) := by
      refine FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoLeftCoordPublic S i i)
        (Zvar := fun qv : (X × Y) × Bool => qv.1.1)
        (Zvar' := fun _ : (X × Y) × Bool => xy.1)
        (c := generalRaoLeftCoordPublicOfPublic i (xy.1, r) i)
        hleft ?_
      intro qv hqv
      have htarget := congrArg GeneralRaoCoordPublic.targetLeft hqv
      simp [generalRaoLeftCoordPublic, generalRaoLeftCoordPublicOfPublic] at htarget
      exact htarget
    rw [hpairConst, hleftConst]
    rw [FDist.condFst_const_right_of_marginal_ne_zero
      (μ := G.q.prod generalRaoFairBool)
      (Cvar := generalRaoPairCoordPublic S i i)
      (a0 := xy.1)
      (c := generalRaoPairCoordPublicOfPublic i (xy, r) i)
      hpair]
    rw [FDist.condFst_const_right_of_marginal_ne_zero
      (μ := G.q.prod generalRaoFairBool)
      (Cvar := generalRaoLeftCoordPublic S i i)
      (a0 := xy.1)
      (c := generalRaoLeftCoordPublicOfPublic i (xy.1, r) i)
      hleft]
  · exact
      FDist.condFst_eq_of_public_event_iff
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoPairCoordPublic S i j)
        (Cvar' := generalRaoLeftCoordPublic S i j)
        (Zvar := fun qv : (X × Y) × Bool => qv.1.1)
        (c := generalRaoPairCoordPublicOfPublic i (xy, r) j)
        (c' := generalRaoLeftCoordPublicOfPublic i (xy.1, r) j)
        hpair
        (by
          intro qv
          simp [generalRaoPairCoordPublic, generalRaoLeftCoordPublic,
            generalRaoPairCoordPublicOfPublic, generalRaoLeftCoordPublicOfPublic, hji])

omit [Nonempty A] [Nonempty B] [Nonempty X] in
/-- At one coordinate, Bob's question has the same conditional law given the coordinate data that
records both target questions (`generalRaoPairCoordPublic`) as given the data that records only
Bob's target question (`generalRaoRightCoordPublic`). -/
theorem _root_.Games.Game.generalRaoPairCoord_right_condFst_eq_rightCoord_right_condFst
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (xy : X × Y) (r : GeneralRaoR X Y n)
    (hpair :
      (((G.q.prod generalRaoFairBool).map (generalRaoPairCoordPublic S i j)).p
        (generalRaoPairCoordPublicOfPublic i (xy, r) j) ≠ 0))
    (hright :
      (((G.q.prod generalRaoFairBool).map (generalRaoRightCoordPublic S i j)).p
        (generalRaoRightCoordPublicOfPublic i (xy.2, r) j) ≠ 0)) :
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoPairCoordPublic S i j qv, qv.1.2)).condFst
        (generalRaoPairCoordPublicOfPublic i (xy, r) j)) =
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoRightCoordPublic S i j qv, qv.1.2)).condFst
          (generalRaoRightCoordPublicOfPublic i (xy.2, r) j)) := by
  classical
  by_cases hji : j = i
  · subst j
    have hpairConst :
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoPairCoordPublic S i i qv, qv.1.2)).condFst
            (generalRaoPairCoordPublicOfPublic i (xy, r) i)) =
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoPairCoordPublic S i i qv, xy.2)).condFst
              (generalRaoPairCoordPublicOfPublic i (xy, r) i)) := by
      refine FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoPairCoordPublic S i i)
        (Zvar := fun qv : (X × Y) × Bool => qv.1.2)
        (Zvar' := fun _ : (X × Y) × Bool => xy.2)
        (c := generalRaoPairCoordPublicOfPublic i (xy, r) i)
        hpair ?_
      intro qv hqv
      have htarget := congrArg GeneralRaoCoordPublic.targetRight hqv
      simp [generalRaoPairCoordPublic, generalRaoPairCoordPublicOfPublic] at htarget
      exact htarget
    have hrightConst :
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoRightCoordPublic S i i qv, qv.1.2)).condFst
            (generalRaoRightCoordPublicOfPublic i (xy.2, r) i)) =
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoRightCoordPublic S i i qv, xy.2)).condFst
              (generalRaoRightCoordPublicOfPublic i (xy.2, r) i)) := by
      refine FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoRightCoordPublic S i i)
        (Zvar := fun qv : (X × Y) × Bool => qv.1.2)
        (Zvar' := fun _ : (X × Y) × Bool => xy.2)
        (c := generalRaoRightCoordPublicOfPublic i (xy.2, r) i)
        hright ?_
      intro qv hqv
      have htarget := congrArg GeneralRaoCoordPublic.targetRight hqv
      simp [generalRaoRightCoordPublic, generalRaoRightCoordPublicOfPublic] at htarget
      exact htarget
    rw [hpairConst, hrightConst]
    rw [FDist.condFst_const_right_of_marginal_ne_zero
      (μ := G.q.prod generalRaoFairBool)
      (Cvar := generalRaoPairCoordPublic S i i)
      (a0 := xy.2)
      (c := generalRaoPairCoordPublicOfPublic i (xy, r) i)
      hpair]
    rw [FDist.condFst_const_right_of_marginal_ne_zero
      (μ := G.q.prod generalRaoFairBool)
      (Cvar := generalRaoRightCoordPublic S i i)
      (a0 := xy.2)
      (c := generalRaoRightCoordPublicOfPublic i (xy.2, r) i)
      hright]
  · exact
      FDist.condFst_eq_of_public_event_iff
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoPairCoordPublic S i j)
        (Cvar' := generalRaoRightCoordPublic S i j)
        (Zvar := fun qv : (X × Y) × Bool => qv.1.2)
        (c := generalRaoPairCoordPublicOfPublic i (xy, r) j)
        (c' := generalRaoRightCoordPublicOfPublic i (xy.2, r) j)
        hpair
        (by
          intro qv
          simp [generalRaoPairCoordPublic, generalRaoRightCoordPublic,
            generalRaoPairCoordPublicOfPublic, generalRaoRightCoordPublicOfPublic, hji])

omit [Nonempty A] [Nonempty B] [Nonempty Y] in
/-- Alice's question vector has the same law given `(X_i, Y_i, R_{-i}) = (xy, r)` as given
`(X_i, R_{-i}) = (xy.1, r)`. -/
theorem _root_.Games.Game.generalRaoPairPublic_leftViews_condFst_eq_leftPublic_leftViews_condFst
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (xy : X × Y) (r : GeneralRaoR X Y n)
    (hc : ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv).p
      (xy, r) ≠ 0) :
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoPairPublicVar S i rv, qx rv.1)).condFst (xy, r)) =
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoLeftPublicVar S i rv, qx rv.1)).condFst (xy.1, r)) := by
  classical
  let μ : FDist (Fin n → (X × Y) × Bool) :=
    FDist.pi fun _ : Fin n => G.q.prod generalRaoFairBool
  let pack : (Fin n → (X × Y) × Bool) → (Fin n → X × Y) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let CPairGlob : ((Fin n → X × Y) × (Fin n → Bool)) →
      (X × Y) × GeneralRaoR X Y n :=
    generalRaoPairPublicVar S i
  let CLeftGlob : ((Fin n → X × Y) × (Fin n → Bool)) → X × GeneralRaoR X Y n :=
    generalRaoLeftPublicVar S i
  let CPairVec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoPairCoordPublic S i j (z j)
  let CLeftVec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoLeftCoordPublic S i j (z j)
  let pairVec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoPairCoordPublicOfPublic i (xy, r)
  let leftVec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoLeftCoordPublicOfPublic i (xy.1, r)
  let Uvar : (Fin n → (X × Y) × Bool) → Fin n → X := fun z j => (z j).1.1
  have hsource : G.generalRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.generalRaoSource_eq_pi_pair n
  have hPairIff : ∀ z, CPairGlob (pack z) = (xy, r) ↔ CPairVec z = pairVec := by
    intro z
    exact (generalRaoPairCoordPublic_eq_public_iff S i (xy, r) (pack z)).symm
  have hLeftIff : ∀ z, CLeftGlob (pack z) = (xy.1, r) ↔ CLeftVec z = leftVec := by
    intro z
    exact (generalRaoLeftCoordPublic_eq_public_iff S i (xy.1, r) (pack z)).symm
  have hcpack : ((μ.map fun z => CPairGlob (pack z)).p (xy, r) ≠ 0) := by
    simpa [hsource, μ, pack, CPairGlob, FDist.map_map] using hc
  have hPairProb :
      (μ.map CPairVec).p pairVec ≠ 0 := by
    have hprob :
        (μ.map CPairVec).p pairVec = (μ.map fun z => CPairGlob (pack z)).p (xy, r) := by
      rw [FDist.map_apply, FDist.map_apply]
      apply FDist.probNNReal_congr
      intro z
      exact (hPairIff z).symm
    rw [hprob]
    exact hcpack
  have hleftPublic :
      ((G.generalRaoSource n).map (generalRaoLeftPublicVar S i)).p (xy.1, r) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv)
        (fun c : (X × Y) × GeneralRaoR X Y n => (c.1.1, c.2))
        (a := (xy, r))
        hc
    simpa [FDist.map_map, generalRaoPairPublicVar, generalRaoLeftPublicVar, qx] using hmap
  have hleftpack : ((μ.map fun z => CLeftGlob (pack z)).p (xy.1, r) ≠ 0) := by
    simpa [hsource, μ, pack, CLeftGlob, FDist.map_map] using hleftPublic
  have hLeftProb :
      (μ.map CLeftVec).p leftVec ≠ 0 := by
    have hprob :
        (μ.map CLeftVec).p leftVec = (μ.map fun z => CLeftGlob (pack z)).p (xy.1, r) := by
      rw [FDist.map_apply, FDist.map_apply]
      apply FDist.probNNReal_congr
      intro z
      exact (hLeftIff z).symm
    rw [hprob]
    exact hleftpack
  have hPair :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => CPairGlob (pack z)) (Cvar' := CPairVec)
      (Zvar := Uvar) (c := (xy, r)) (c' := pairVec) hcpack hPairIff
  have hLeft :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => CLeftGlob (pack z)) (Cvar' := CLeftVec)
      (Zvar := Uvar) (c := (xy.1, r)) (c' := leftVec) hleftpack hLeftIff
  apply FDist.ext
  intro xs
  rw [hsource]
  repeat rw [FDist.map_map]
  change
    (((μ.map fun z => (CPairGlob (pack z), Uvar z)).condFst (xy, r)).p xs) =
      (((μ.map fun z => (CLeftGlob (pack z), Uvar z)).condFst (xy.1, r)).p xs)
  rw [hPair, hLeft]
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
    (Cvar := fun j => generalRaoPairCoordPublic S i j)
    (Zvar := fun _ qv => qv.1.1)
    pairVec hPairProb xs]
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
    (Cvar := fun j => generalRaoLeftCoordPublic S i j)
    (Zvar := fun _ qv => qv.1.1)
    leftVec hLeftProb xs]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  have hPairLocal :
      (((G.q.prod generalRaoFairBool).map (generalRaoPairCoordPublic S i j)).p
        (pairVec j) ≠ 0) :=
    FDist.pi_map_public_coord_ne_zero_of_ne_zero
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoPairCoordPublic S i j)
      pairVec hPairProb j
  have hLeftLocal :
      (((G.q.prod generalRaoFairBool).map (generalRaoLeftCoordPublic S i j)).p
        (leftVec j) ≠ 0) :=
    FDist.pi_map_public_coord_ne_zero_of_ne_zero
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoLeftCoordPublic S i j)
      leftVec hLeftProb j
  have hlocal :=
    G.generalRaoPairCoord_left_condFst_eq_leftCoord_left_condFst
      S i j xy r hPairLocal hLeftLocal
  exact congrArg (fun ν : FDist X => ν.p (xs j)) hlocal

omit [Nonempty A] [Nonempty B] [Nonempty X] in
/-- Bob's question vector has the same law given `(X_i, Y_i, R_{-i}) = (xy, r)` as given
`(Y_i, R_{-i}) = (xy.2, r)`. -/
theorem _root_.Games.Game.generalRaoPairPublic_rightViews_condFst_eq_rightPublic_rightViews_condFst
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (xy : X × Y) (r : GeneralRaoR X Y n)
    (hc : ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv).p
      (xy, r) ≠ 0) :
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoPairPublicVar S i rv, qy rv.1)).condFst (xy, r)) =
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoRightPublicVar S i rv, qy rv.1)).condFst (xy.2, r)) := by
  classical
  let μ : FDist (Fin n → (X × Y) × Bool) :=
    FDist.pi fun _ : Fin n => G.q.prod generalRaoFairBool
  let pack : (Fin n → (X × Y) × Bool) → (Fin n → X × Y) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let CPairGlob : ((Fin n → X × Y) × (Fin n → Bool)) →
      (X × Y) × GeneralRaoR X Y n :=
    generalRaoPairPublicVar S i
  let CRightGlob : ((Fin n → X × Y) × (Fin n → Bool)) → Y × GeneralRaoR X Y n :=
    generalRaoRightPublicVar S i
  let CPairVec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoPairCoordPublic S i j (z j)
  let CRightVec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoRightCoordPublic S i j (z j)
  let pairVec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoPairCoordPublicOfPublic i (xy, r)
  let rightVec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoRightCoordPublicOfPublic i (xy.2, r)
  let Vvar : (Fin n → (X × Y) × Bool) → Fin n → Y := fun z j => (z j).1.2
  have hsource : G.generalRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.generalRaoSource_eq_pi_pair n
  have hPairIff : ∀ z, CPairGlob (pack z) = (xy, r) ↔ CPairVec z = pairVec := by
    intro z
    exact (generalRaoPairCoordPublic_eq_public_iff S i (xy, r) (pack z)).symm
  have hRightIff : ∀ z, CRightGlob (pack z) = (xy.2, r) ↔ CRightVec z = rightVec := by
    intro z
    exact (generalRaoRightCoordPublic_eq_public_iff S i (xy.2, r) (pack z)).symm
  have hcpack : ((μ.map fun z => CPairGlob (pack z)).p (xy, r) ≠ 0) := by
    simpa [hsource, μ, pack, CPairGlob, FDist.map_map] using hc
  have hPairProb :
      (μ.map CPairVec).p pairVec ≠ 0 := by
    have hprob :
        (μ.map CPairVec).p pairVec = (μ.map fun z => CPairGlob (pack z)).p (xy, r) := by
      rw [FDist.map_apply, FDist.map_apply]
      apply FDist.probNNReal_congr
      intro z
      exact (hPairIff z).symm
    rw [hprob]
    exact hcpack
  have hrightPublic :
      ((G.generalRaoSource n).map (generalRaoRightPublicVar S i)).p (xy.2, r) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv)
        (fun c : (X × Y) × GeneralRaoR X Y n => (c.1.2, c.2))
        (a := (xy, r))
        hc
    simpa [FDist.map_map, generalRaoPairPublicVar, generalRaoRightPublicVar, qy] using hmap
  have hrightpack : ((μ.map fun z => CRightGlob (pack z)).p (xy.2, r) ≠ 0) := by
    simpa [hsource, μ, pack, CRightGlob, FDist.map_map] using hrightPublic
  have hRightProb :
      (μ.map CRightVec).p rightVec ≠ 0 := by
    have hprob :
        (μ.map CRightVec).p rightVec = (μ.map fun z => CRightGlob (pack z)).p (xy.2, r) := by
      rw [FDist.map_apply, FDist.map_apply]
      apply FDist.probNNReal_congr
      intro z
      exact (hRightIff z).symm
    rw [hprob]
    exact hrightpack
  have hPair :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => CPairGlob (pack z)) (Cvar' := CPairVec)
      (Zvar := Vvar) (c := (xy, r)) (c' := pairVec) hcpack hPairIff
  have hRight :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => CRightGlob (pack z)) (Cvar' := CRightVec)
      (Zvar := Vvar) (c := (xy.2, r)) (c' := rightVec) hrightpack hRightIff
  apply FDist.ext
  intro ys
  rw [hsource]
  repeat rw [FDist.map_map]
  change
    (((μ.map fun z => (CPairGlob (pack z), Vvar z)).condFst (xy, r)).p ys) =
      (((μ.map fun z => (CRightGlob (pack z), Vvar z)).condFst (xy.2, r)).p ys)
  rw [hPair, hRight]
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
    (Cvar := fun j => generalRaoPairCoordPublic S i j)
    (Zvar := fun _ qv => qv.1.2)
    pairVec hPairProb ys]
  rw [FDist.pi_condFst_apply_forall
    (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
    (Cvar := fun j => generalRaoRightCoordPublic S i j)
    (Zvar := fun _ qv => qv.1.2)
    rightVec hRightProb ys]
  refine Finset.prod_congr rfl ?_
  intro j _hj
  have hPairLocal :
      (((G.q.prod generalRaoFairBool).map (generalRaoPairCoordPublic S i j)).p
        (pairVec j) ≠ 0) :=
    FDist.pi_map_public_coord_ne_zero_of_ne_zero
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoPairCoordPublic S i j)
      pairVec hPairProb j
  have hRightLocal :
      (((G.q.prod generalRaoFairBool).map (generalRaoRightCoordPublic S i j)).p
        (rightVec j) ≠ 0) :=
    FDist.pi_map_public_coord_ne_zero_of_ne_zero
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoRightCoordPublic S i j)
      rightVec hRightProb j
  have hlocal :=
    G.generalRaoPairCoord_right_condFst_eq_rightCoord_right_condFst
      S i j xy r hPairLocal hRightLocal
  exact congrArg (fun ν : FDist Y => ν.p (ys j)) hlocal

end

end

end Games.Rao
