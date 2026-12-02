import Games.Rao.General.Variables.Public

/-!
# Product law given the full-target conditioning variable

This file lifts the coordinatewise conditional independence of the general Rao construction to
the full-target variable `((X_i, Y_i), R_{-i})`: given its value, the repeated Alice and Bob
question vectors of Rao's source are independent. This is the product law that is then
conditioned on Alice's selected answer tuple and on winning the selected coordinates.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y]

/-- One-coordinate conditional independence given the full-target data: conditioned on a positive
value of `generalRaoPairCoordPublic S i j`, the coordinate's Alice and Bob questions are
independent. At the target coordinate both questions are fixed; on selected coordinates the
question pair is fixed; on the remaining coordinates the mask fixes exactly one of the two
questions. -/
theorem _root_.Games.Game.generalRaoPairCoord_endpoint_condIndep_givenPublic
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (c : GeneralRaoCoordPublic X Y)
    (hc :
      (((G.q.prod generalRaoFairBool).map (generalRaoPairCoordPublic S i j)).p c ≠ 0)) :
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoPairCoordPublic S i j qv, (qv.1.1, qv.1.2))).condFst c) =
      ((((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoPairCoordPublic S i j qv, qv.1.1)).condFst c).bind fun x =>
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoPairCoordPublic S i j qv, qv.1.2)).condFst c).map fun y =>
              (x, y)) := by
  classical
  by_cases hjS : j ∈ S
  · refine FDist.condFst_pair_eq_prod_of_left_determined
      (μ := G.q.prod generalRaoFairBool)
      (Cvar := generalRaoPairCoordPublic S i j)
      (Avar := fun qv : (X × Y) × Bool => qv.1.1)
      (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
      c hc (match c.question with | some q => q.1 | none => Classical.choice inferInstance) ?_
    intro qv hqv
    have hquestion := congrArg GeneralRaoCoordPublic.question hqv
    simp [generalRaoPairCoordPublic, hjS] at hquestion
    cases hcq : c.question with
    | none => simp [hcq] at hquestion
    | some q =>
        simp [hcq] at hquestion
        simp [hquestion]
  · by_cases hji : j = i
    · refine FDist.condFst_pair_eq_prod_of_left_determined
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoPairCoordPublic S i j)
        (Avar := fun qv : (X × Y) × Bool => qv.1.1)
        (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
        c hc
        (match c.targetLeft with | some x => x | none => Classical.choice inferInstance) ?_
      intro qv hqv
      have ht := congrArg GeneralRaoCoordPublic.targetLeft hqv
      simp [generalRaoPairCoordPublic, hji] at ht
      cases hct : c.targetLeft with
      | none => simp [hct] at ht
      | some x =>
          simp [hct] at ht
          exact ht
    · by_cases hmask : c.mask = true
      · refine FDist.condFst_pair_eq_prod_of_left_determined
          (μ := G.q.prod generalRaoFairBool)
          (Cvar := generalRaoPairCoordPublic S i j)
          (Avar := fun qv : (X × Y) × Bool => qv.1.1)
          (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
          c hc
          (match c.side with
            | some (Sum.inl x) => x
            | _ => Classical.choice inferInstance) ?_
        intro qv hqv
        have hmask_qv := congrArg GeneralRaoCoordPublic.mask hqv
        have hside := congrArg GeneralRaoCoordPublic.side hqv
        simp [generalRaoPairCoordPublic, hjS, hji] at hmask_qv hside
        have hqvtrue : qv.2 = true := hmask_qv.trans hmask
        simp [hqvtrue] at hside
        cases hcs : c.side with
        | none => simp [hcs] at hside
        | some s =>
            cases s with
            | inl x =>
                simp [hcs] at hside
                exact hside
            | inr y =>
                simp [hcs] at hside
      · refine FDist.condFst_pair_eq_prod_of_right_determined
          (μ := G.q.prod generalRaoFairBool)
          (Cvar := generalRaoPairCoordPublic S i j)
          (Avar := fun qv : (X × Y) × Bool => qv.1.1)
          (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
          c hc
          (match c.side with
            | some (Sum.inr y) => y
            | _ => Classical.choice inferInstance) ?_
        intro qv hqv
        have hmask_qv := congrArg GeneralRaoCoordPublic.mask hqv
        have hside := congrArg GeneralRaoCoordPublic.side hqv
        simp [generalRaoPairCoordPublic, hjS, hji] at hmask_qv hside
        have hcfalse : c.mask = false := Bool.eq_false_iff.mpr hmask
        have hqvfalse : qv.2 = false := hmask_qv.trans hcfalse
        simp [hqvfalse] at hside
        cases hcs : c.side with
        | none => simp [hcs] at hside
        | some s =>
            cases s with
            | inl x => simp [hcs] at hside
            | inr y =>
                simp [hcs] at hside
                exact hside

/-- Under the iid question/mask source, conditioned on a value `c` with positive mass of the
coordinatewise full-target data, the repeated Alice and Bob question vectors are independent. -/
theorem _root_.Games.Game.generalRaoPairCoordPublic_views_condIndep
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → GeneralRaoCoordPublic X Y)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map
      (fun qvs j => generalRaoPairCoordPublic S i j (qvs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
      (fun j => generalRaoPairCoordPublic S i j (qvs j),
        (fun j => (qvs j).1.1, fun j => (qvs j).1.2))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
        (fun j => generalRaoPairCoordPublic S i j (qvs j),
          fun j => (qvs j).1.1)).condFst c).bind
        fun xs =>
          (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
            (fun j => generalRaoPairCoordPublic S i j (qvs j),
              fun j => (qvs j).1.2)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoPairCoordPublic S i j)
      (Uvar := fun _ qv => qv.1.1)
      (Vvar := fun _ qv => qv.1.2)
      (Amap := id)
      (Bmap := id)
      (fun j cj hcj => G.generalRaoPairCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

/-- Given `((X_i, Y_i), R_{-i}) = c` with positive mass, the repeated Alice and Bob question
vectors of Rao's source are independent. -/
theorem _root_.Games.Game.generalRaoPair_views_condIndep_givenPublic
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : (X × Y) × GeneralRaoR X Y n)
    (hc :
      ((G.generalRaoSource n).map fun rv =>
        generalRaoPairPublicVar S i rv).p c ≠ 0) :
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoPairPublicVar S i rv, (qx rv.1, qy rv.1))).condFst c) =
      ((((G.generalRaoSource n).map fun rv =>
        (generalRaoPairPublicVar S i rv, qx rv.1)).condFst c).bind
        fun xs =>
          (((G.generalRaoSource n).map fun rv =>
            (generalRaoPairPublicVar S i rv, qy rv.1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  let μ : FDist (Fin n → (X × Y) × Bool) :=
    FDist.pi fun _ : Fin n => G.q.prod generalRaoFairBool
  let pack : (Fin n → (X × Y) × Bool) → (Fin n → X × Y) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → X × Y) × (Fin n → Bool)) → (X × Y) × GeneralRaoR X Y n :=
    generalRaoPairPublicVar S i
  let Cvec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoPairCoordPublic S i j (z j)
  let cvec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoPairCoordPublicOfPublic i c
  let Uvar : (Fin n → (X × Y) × Bool) → Fin n → X := fun z j => (z j).1.1
  let Vvar : (Fin n → (X × Y) × Bool) → Fin n → Y := fun z j => (z j).1.2
  have hsource : G.generalRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.generalRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (generalRaoPairCoordPublic_eq_public_iff S i c (pack z)).symm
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
    exact G.generalRaoPairCoordPublic_views_condIndep n S i cvec hcvec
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

end

end

end Games.Rao
