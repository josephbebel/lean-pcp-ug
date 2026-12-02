import Probability.FDist.Pi.Disintegration
import Games.Rao.General.Variables.Basic

/-!
# Rao question/mask conditional independence for arbitrary games

This file proves the conditional independence behind Lemma 28 of Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*: under the iid source of question pairs and fair coin
masks, once Rao's variable `R` and Alice's (respectively Bob's) target question are fixed, the
repeated Alice question vector and the repeated Bob question vector are independent, and hence so
are Alice's and Bob's answers on the selected coordinates. The conditioning data is
coordinatewise (`GeneralRaoCoordPublic`), so the statement reduces to a one-coordinate case
analysis and the product disintegration lemma `FDist.pi_condFst_private_maps_eq_prod_of_local`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

/-- One coordinate of the conditioning data for Rao's arbitrary-game question/mask source: the
coordinate's mask bit, its question pair if the coordinate is selected, the question of the side
chosen by the mask if it is an outside non-target coordinate, and (in `targetLeft`/`targetRight`)
Alice's or Bob's question if it is the target coordinate. -/
structure _root_.Games.Game.GeneralRaoCoordPublic (X : Type uX) (Y : Type uY) where
  mask : Bool
  question : Option (X × Y)
  side : Option (X ⊕ Y)
  targetLeft : Option X
  targetRight : Option Y
deriving Fintype, DecidableEq

/-- The coordinate-`j` conditioning data on Alice's side, computed from the coordinate's
`(question, mask)` pair: the coordinate-`j` part of Rao's variable `R`, plus Alice's question when
`j` is the target coordinate `i`. -/
def _root_.Games.Game.generalRaoLeftCoordPublic
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (qv : (X × Y) × Bool) : GeneralRaoCoordPublic X Y where
  mask := qv.2
  question := if j ∈ S then some qv.1 else none
  side :=
    if j ∈ S then none
    else if j = i then none
    else if qv.2 then some (Sum.inl qv.1.1)
    else some (Sum.inr qv.1.2)
  targetLeft := if j = i then some qv.1.1 else none
  targetRight := none

/-- The coordinate-`j` conditioning data on Bob's side, computed from the coordinate's
`(question, mask)` pair: the coordinate-`j` part of Rao's variable `R`, plus Bob's question when
`j` is the target coordinate `i`. -/
def _root_.Games.Game.generalRaoRightCoordPublic
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (qv : (X × Y) × Bool) : GeneralRaoCoordPublic X Y where
  mask := qv.2
  question := if j ∈ S then some qv.1 else none
  side :=
    if j ∈ S then none
    else if j = i then none
    else if qv.2 then some (Sum.inl qv.1.1)
    else some (Sum.inr qv.1.2)
  targetLeft := none
  targetRight := if j = i then some qv.1.2 else none

/-- Alice's selected answer tuple as a function of a completed Alice question vector. -/
def _root_.Games.Game.generalRaoSelectedAliceFromLeftViews
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (xs : Fin n → X) : SelectedAnswers A S :=
  fun j => σ.1 xs j.1

/-- Bob's selected answer tuple as a function of a completed Bob question vector. -/
def _root_.Games.Game.generalRaoSelectedBobFromRightViews
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (ys : Fin n → Y) : SelectedAnswers B S :=
  fun j => σ.2 ys j.1

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] in
@[simp]
theorem _root_.Games.Game.generalRaoSelectedAliceFromLeftViews_qx
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (q : Fin n → X × Y) :
    generalRaoSelectedAliceFromLeftViews n σ S (qx q) =
      selectedAliceAnswers σ S q := by
  rfl

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] in
@[simp]
theorem _root_.Games.Game.generalRaoSelectedBobFromRightViews_qy
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (q : Fin n → X × Y) :
    generalRaoSelectedBobFromRightViews n σ S (qy q) =
      selectedBobAnswers σ S q := by
  rfl

omit [Nonempty A] [Nonempty B] in
/-- One-coordinate conditional independence on Alice's side: conditioned on a value `c` of
`generalRaoLeftCoordPublic S i j` with positive mass, the coordinate's Alice and Bob questions are
independent. -/
theorem _root_.Games.Game.generalRaoLeftCoord_endpoint_condIndep_givenPublic
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (c : GeneralRaoCoordPublic X Y)
    (hc :
      (((G.q.prod generalRaoFairBool).map (generalRaoLeftCoordPublic S i j)).p c ≠ 0)) :
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoLeftCoordPublic S i j qv, (qv.1.1, qv.1.2))).condFst c) =
      ((((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoLeftCoordPublic S i j qv, qv.1.1)).condFst c).bind fun x =>
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoLeftCoordPublic S i j qv, qv.1.2)).condFst c).map fun y =>
              (x, y)) := by
  classical
  by_cases hjS : j ∈ S
  · refine FDist.condFst_pair_eq_prod_of_left_determined
      (μ := G.q.prod generalRaoFairBool)
      (Cvar := generalRaoLeftCoordPublic S i j)
      (Avar := fun qv : (X × Y) × Bool => qv.1.1)
      (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
      c hc (match c.question with | some q => q.1 | none => G.generalRaoDefaultQuestion.1) ?_
    intro qv hqv
    have hquestion := congrArg GeneralRaoCoordPublic.question hqv
    simp [generalRaoLeftCoordPublic, hjS] at hquestion
    cases hcq : c.question with
    | none => simp [hcq] at hquestion
    | some q =>
        simp [hcq] at hquestion
        simp [hquestion]
  · by_cases hji : j = i
    · refine FDist.condFst_pair_eq_prod_of_left_determined
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoLeftCoordPublic S i j)
        (Avar := fun qv : (X × Y) × Bool => qv.1.1)
        (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
        c hc
        (match c.targetLeft with | some x => x | none => G.generalRaoDefaultQuestion.1) ?_
      intro qv hqv
      have ht := congrArg GeneralRaoCoordPublic.targetLeft hqv
      simp [generalRaoLeftCoordPublic, hji] at ht
      cases hct : c.targetLeft with
      | none => simp [hct] at ht
      | some x =>
          simp [hct] at ht
          exact ht
    · by_cases hmask : c.mask = true
      · refine FDist.condFst_pair_eq_prod_of_left_determined
          (μ := G.q.prod generalRaoFairBool)
          (Cvar := generalRaoLeftCoordPublic S i j)
          (Avar := fun qv : (X × Y) × Bool => qv.1.1)
          (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
          c hc
          (match c.side with
            | some (Sum.inl x) => x
            | _ => G.generalRaoDefaultQuestion.1) ?_
        intro qv hqv
        have hmask_qv := congrArg GeneralRaoCoordPublic.mask hqv
        have hside := congrArg GeneralRaoCoordPublic.side hqv
        simp [generalRaoLeftCoordPublic, hjS, hji] at hmask_qv hside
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
          (Cvar := generalRaoLeftCoordPublic S i j)
          (Avar := fun qv : (X × Y) × Bool => qv.1.1)
          (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
          c hc
          (match c.side with
            | some (Sum.inr y) => y
            | _ => G.generalRaoDefaultQuestion.2) ?_
        intro qv hqv
        have hmask_qv := congrArg GeneralRaoCoordPublic.mask hqv
        have hside := congrArg GeneralRaoCoordPublic.side hqv
        simp [generalRaoLeftCoordPublic, hjS, hji] at hmask_qv hside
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

omit [Nonempty A] [Nonempty B] in
/-- One-coordinate conditional independence on Bob's side: conditioned on a value `c` of
`generalRaoRightCoordPublic S i j` with positive mass, the coordinate's Alice and Bob questions are
independent. -/
theorem _root_.Games.Game.generalRaoRightCoord_endpoint_condIndep_givenPublic
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (c : GeneralRaoCoordPublic X Y)
    (hc :
      (((G.q.prod generalRaoFairBool).map (generalRaoRightCoordPublic S i j)).p c ≠ 0)) :
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoRightCoordPublic S i j qv, (qv.1.1, qv.1.2))).condFst c) =
      ((((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoRightCoordPublic S i j qv, qv.1.1)).condFst c).bind fun x =>
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoRightCoordPublic S i j qv, qv.1.2)).condFst c).map fun y =>
              (x, y)) := by
  classical
  by_cases hjS : j ∈ S
  · refine FDist.condFst_pair_eq_prod_of_left_determined
      (μ := G.q.prod generalRaoFairBool)
      (Cvar := generalRaoRightCoordPublic S i j)
      (Avar := fun qv : (X × Y) × Bool => qv.1.1)
      (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
      c hc (match c.question with | some q => q.1 | none => G.generalRaoDefaultQuestion.1) ?_
    intro qv hqv
    have hquestion := congrArg GeneralRaoCoordPublic.question hqv
    simp [generalRaoRightCoordPublic, hjS] at hquestion
    cases hcq : c.question with
    | none => simp [hcq] at hquestion
    | some q =>
        simp [hcq] at hquestion
        simp [hquestion]
  · by_cases hji : j = i
    · refine FDist.condFst_pair_eq_prod_of_right_determined
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoRightCoordPublic S i j)
        (Avar := fun qv : (X × Y) × Bool => qv.1.1)
        (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
        c hc
        (match c.targetRight with | some y => y | none => G.generalRaoDefaultQuestion.2) ?_
      intro qv hqv
      have ht := congrArg GeneralRaoCoordPublic.targetRight hqv
      simp [generalRaoRightCoordPublic, hji] at ht
      cases hct : c.targetRight with
      | none => simp [hct] at ht
      | some y =>
          simp [hct] at ht
          exact ht
    · by_cases hmask : c.mask = true
      · refine FDist.condFst_pair_eq_prod_of_left_determined
          (μ := G.q.prod generalRaoFairBool)
          (Cvar := generalRaoRightCoordPublic S i j)
          (Avar := fun qv : (X × Y) × Bool => qv.1.1)
          (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
          c hc
          (match c.side with
            | some (Sum.inl x) => x
            | _ => G.generalRaoDefaultQuestion.1) ?_
        intro qv hqv
        have hmask_qv := congrArg GeneralRaoCoordPublic.mask hqv
        have hside := congrArg GeneralRaoCoordPublic.side hqv
        simp [generalRaoRightCoordPublic, hjS, hji] at hmask_qv hside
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
          (Cvar := generalRaoRightCoordPublic S i j)
          (Avar := fun qv : (X × Y) × Bool => qv.1.1)
          (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
          c hc
          (match c.side with
            | some (Sum.inr y) => y
            | _ => G.generalRaoDefaultQuestion.2) ?_
        intro qv hqv
        have hmask_qv := congrArg GeneralRaoCoordPublic.mask hqv
        have hside := congrArg GeneralRaoCoordPublic.side hqv
        simp [generalRaoRightCoordPublic, hjS, hji] at hmask_qv hside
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
coordinatewise Alice-side data, Alice's and Bob's answers on the selected coordinates are
independent. -/
theorem _root_.Games.Game.generalRaoLeftCoordPublic_selectedAnswers_condIndep
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → GeneralRaoCoordPublic X Y)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map
      (fun qvs j => generalRaoLeftCoordPublic S i j (qvs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
      (fun j => generalRaoLeftCoordPublic S i j (qvs j),
        (generalRaoSelectedAliceFromLeftViews n σ S (fun j => (qvs j).1.1),
          generalRaoSelectedBobFromRightViews n σ S (fun j => (qvs j).1.2)))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
        (fun j => generalRaoLeftCoordPublic S i j (qvs j),
          generalRaoSelectedAliceFromLeftViews n σ S (fun j => (qvs j).1.1))).condFst c).bind
        fun a =>
          (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
            (fun j => generalRaoLeftCoordPublic S i j (qvs j),
              generalRaoSelectedBobFromRightViews n σ S (fun j => (qvs j).1.2))).condFst c).map
            fun b => (a, b)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoLeftCoordPublic S i j)
      (Uvar := fun _ qv => qv.1.1)
      (Vvar := fun _ qv => qv.1.2)
      (Amap := generalRaoSelectedAliceFromLeftViews n σ S)
      (Bmap := generalRaoSelectedBobFromRightViews n σ S)
      (fun j cj hcj => G.generalRaoLeftCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

/-- Under the iid question/mask source, conditioned on a value `c` with positive mass of the
coordinatewise Bob-side data, Alice's and Bob's answers on the selected coordinates are
independent. -/
theorem _root_.Games.Game.generalRaoRightCoordPublic_selectedAnswers_condIndep
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → GeneralRaoCoordPublic X Y)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map
      (fun qvs j => generalRaoRightCoordPublic S i j (qvs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
      (fun j => generalRaoRightCoordPublic S i j (qvs j),
        (generalRaoSelectedAliceFromLeftViews n σ S (fun j => (qvs j).1.1),
          generalRaoSelectedBobFromRightViews n σ S (fun j => (qvs j).1.2)))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
        (fun j => generalRaoRightCoordPublic S i j (qvs j),
          generalRaoSelectedAliceFromLeftViews n σ S (fun j => (qvs j).1.1))).condFst c).bind
        fun a =>
          (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
            (fun j => generalRaoRightCoordPublic S i j (qvs j),
              generalRaoSelectedBobFromRightViews n σ S (fun j => (qvs j).1.2))).condFst c).map
            fun b => (a, b)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoRightCoordPublic S i j)
      (Uvar := fun _ qv => qv.1.1)
      (Vvar := fun _ qv => qv.1.2)
      (Amap := generalRaoSelectedAliceFromLeftViews n σ S)
      (Bmap := generalRaoSelectedBobFromRightViews n σ S)
      (fun j cj hcj => G.generalRaoRightCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

omit [Nonempty A] [Nonempty B] in
/-- Under the iid question/mask source, conditioned on a value `c` with positive mass of the
coordinatewise Alice-side data, the repeated Alice and Bob question vectors are independent. -/
theorem _root_.Games.Game.generalRaoLeftCoordPublic_views_condIndep
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → GeneralRaoCoordPublic X Y)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map
      (fun qvs j => generalRaoLeftCoordPublic S i j (qvs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
      (fun j => generalRaoLeftCoordPublic S i j (qvs j),
        (fun j => (qvs j).1.1, fun j => (qvs j).1.2))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
        (fun j => generalRaoLeftCoordPublic S i j (qvs j),
          fun j => (qvs j).1.1)).condFst c).bind
        fun xs =>
          (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
            (fun j => generalRaoLeftCoordPublic S i j (qvs j),
              fun j => (qvs j).1.2)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoLeftCoordPublic S i j)
      (Uvar := fun _ qv => qv.1.1)
      (Vvar := fun _ qv => qv.1.2)
      (Amap := id)
      (Bmap := id)
      (fun j cj hcj => G.generalRaoLeftCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

omit [Nonempty A] [Nonempty B] in
/-- Under the iid question/mask source, conditioned on a value `c` with positive mass of the
coordinatewise Bob-side data, the repeated Alice and Bob question vectors are independent. -/
theorem _root_.Games.Game.generalRaoRightCoordPublic_views_condIndep
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → GeneralRaoCoordPublic X Y)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map
      (fun qvs j => generalRaoRightCoordPublic S i j (qvs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
      (fun j => generalRaoRightCoordPublic S i j (qvs j),
        (fun j => (qvs j).1.1, fun j => (qvs j).1.2))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
        (fun j => generalRaoRightCoordPublic S i j (qvs j),
          fun j => (qvs j).1.1)).condFst c).bind
        fun xs =>
          (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
            (fun j => generalRaoRightCoordPublic S i j (qvs j),
              fun j => (qvs j).1.2)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoRightCoordPublic S i j)
      (Uvar := fun _ qv => qv.1.1)
      (Vvar := fun _ qv => qv.1.2)
      (Amap := id)
      (Bmap := id)
      (fun j cj hcj => G.generalRaoRightCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

end

end

end Games.Rao
