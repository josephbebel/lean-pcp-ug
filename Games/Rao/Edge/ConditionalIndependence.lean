import Probability.FDist.Pi.Disintegration
import Games.Rao.Edge.Variables

/-!
# Conditional independence of the players' views given Rao's public variable

The proof of Lemma 28 in Rao, *Parallel Repetition in Projection Games and a Concentration Bound*,
uses that, given the public variable, Alice's and Bob's questions (hence their answers) are
independent. This file proves this for the source of independent pairs (edge, mask bit), one per
coordinate, with the public variable written coordinatewise (`EdgeRaoCoordPublic`) and also
revealing one endpoint of the target coordinate `i`. At one coordinate, the two endpoints of the
edge are conditionally independent given the public data; the product lemma
`FDist.pi_condFst_private_maps_eq_prod_of_local` then gives conditional independence of the full
question vectors, and of the answer tuples on `S`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
variable [Nonempty X] [Nonempty Y]

/-- The public data at one coordinate `j`, for the source of (edge, mask bit) pairs: the mask bit
`mask`, the edge `edge` (revealed when `j ∈ S`), the endpoint `side` selected by the mask (revealed
when `j ∉ S` and `j ≠ i`), and, at the target coordinate `i`, Alice's endpoint `targetLeft` or
Bob's endpoint `targetRight`. -/
structure _root_.Games.EdgeProjectionGame.EdgeRaoCoordPublic (G : EdgeProjectionGame X Y A B E) where
  mask : Bool
  edge : Option E
  side : Option (X ⊕ Y)
  targetLeft : Option X
  targetRight : Option Y
deriving Fintype, DecidableEq

/-- The public data at coordinate `j` when Alice's endpoint `left e` of the target coordinate `i`
is revealed. -/
def _root_.Games.EdgeProjectionGame.edgeRaoLeftCoordPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (ev : E × Bool) : EdgeRaoCoordPublic G where
  mask := ev.2
  edge := if j ∈ S then some ev.1 else none
  side :=
    if j ∈ S then none
    else if j = i then none
    else if ev.2 then some (Sum.inl (G.left ev.1))
    else some (Sum.inr (G.right ev.1))
  targetLeft := if j = i then some (G.left ev.1) else none
  targetRight := none

/-- The public data at coordinate `j` when Bob's endpoint `right e` of the target coordinate `i` is
revealed. -/
def _root_.Games.EdgeProjectionGame.edgeRaoRightCoordPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (ev : E × Bool) : EdgeRaoCoordPublic G where
  mask := ev.2
  edge := if j ∈ S then some ev.1 else none
  side :=
    if j ∈ S then none
    else if j = i then none
    else if ev.2 then some (Sum.inl (G.left ev.1))
    else some (Sum.inr (G.right ev.1))
  targetLeft := none
  targetRight := if j = i then some (G.right ev.1) else none

/-- Alice's answers on `S` (and `none` off `S`) as a function of her question vector `xs`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedAliceFromLeftViews
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (xs : Fin n → X) : Fin n → Option A :=
  fun j => if j ∈ S then some (σ.1 xs j) else none

/-- Bob's answers on `S` (and `none` off `S`) as a function of his question vector `ys`. -/
def _root_.Games.EdgeProjectionGame.edgeRaoSelectedBobFromRightViews
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (ys : Fin n → Y) : Fin n → Option B :=
  fun j => if j ∈ S then some (σ.2 ys j) else none

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    [Nonempty X] [Nonempty Y] in
@[simp]
theorem _root_.Games.EdgeProjectionGame.edgeRaoSelectedAliceFromLeftViews_parallel_left
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (es : Fin n → E) :
    edgeRaoSelectedAliceFromLeftViews n σ S ((G.parallelRepeat n).left es) =
      G.edgeRaoA n σ S es := by
  rfl

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    [Nonempty X] [Nonempty Y] in
@[simp]
theorem _root_.Games.EdgeProjectionGame.edgeRaoSelectedBobFromRightViews_parallel_right
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (es : Fin n → E) :
    edgeRaoSelectedBobFromRightViews n σ S ((G.parallelRepeat n).right es) =
      G.edgeRaoB n σ S es := by
  rfl

/-- At one coordinate, with Alice's target endpoint revealed: given the public data `c` (of
positive mass), the two endpoints `left e` and `right e` of the edge are conditionally
independent. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftCoord_endpoint_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (c : EdgeRaoCoordPublic G)
    (hc :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoLeftCoordPublic S i j)).p c ≠ 0)) :
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoLeftCoordPublic S i j ev, (G.left ev.1, G.right ev.1))).condFst c) =
      ((((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoLeftCoordPublic S i j ev, G.left ev.1)).condFst c).bind fun x =>
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoLeftCoordPublic S i j ev, G.right ev.1)).condFst c).map fun y =>
              (x, y)) := by
  classical
  by_cases hjS : j ∈ S
  · refine FDist.condFst_pair_eq_prod_of_left_determined
      (μ := G.q.prod edgeRaoFairBool)
      (Cvar := G.edgeRaoLeftCoordPublic S i j)
      (Avar := fun ev : E × Bool => G.left ev.1)
      (Bvar := fun ev : E × Bool => G.right ev.1)
      c hc (match c.edge with | some e => G.left e | none => Classical.choice inferInstance) ?_
    intro ev hev
    have hedge := congrArg EdgeRaoCoordPublic.edge hev
    simp [edgeRaoLeftCoordPublic, hjS] at hedge
    cases hce : c.edge with
    | none => simp [hce] at hedge
    | some e =>
        simp [hce] at hedge
        simp [hedge]
  · by_cases hji : j = i
    · refine FDist.condFst_pair_eq_prod_of_left_determined
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoLeftCoordPublic S i j)
        (Avar := fun ev : E × Bool => G.left ev.1)
        (Bvar := fun ev : E × Bool => G.right ev.1)
        c hc
        (match c.targetLeft with | some x => x | none => Classical.choice inferInstance) ?_
      intro ev hev
      have ht := congrArg EdgeRaoCoordPublic.targetLeft hev
      simp [edgeRaoLeftCoordPublic, hji] at ht
      cases hct : c.targetLeft with
      | none => simp [hct] at ht
      | some x =>
          simp [hct] at ht
          exact ht
    · by_cases hmask : c.mask = true
      · refine FDist.condFst_pair_eq_prod_of_left_determined
          (μ := G.q.prod edgeRaoFairBool)
          (Cvar := G.edgeRaoLeftCoordPublic S i j)
          (Avar := fun ev : E × Bool => G.left ev.1)
          (Bvar := fun ev : E × Bool => G.right ev.1)
          c hc
          (match c.side with
            | some (Sum.inl x) => x
            | _ => Classical.choice inferInstance) ?_
        intro ev hev
        have hmask_ev := congrArg EdgeRaoCoordPublic.mask hev
        have hside := congrArg EdgeRaoCoordPublic.side hev
        simp [edgeRaoLeftCoordPublic, hjS, hji] at hmask_ev hside
        have hevtrue : ev.2 = true := hmask_ev.trans hmask
        simp [hevtrue] at hside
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
          (μ := G.q.prod edgeRaoFairBool)
          (Cvar := G.edgeRaoLeftCoordPublic S i j)
          (Avar := fun ev : E × Bool => G.left ev.1)
          (Bvar := fun ev : E × Bool => G.right ev.1)
          c hc
          (match c.side with
            | some (Sum.inr y) => y
            | _ => Classical.choice inferInstance) ?_
        intro ev hev
        have hmask_ev := congrArg EdgeRaoCoordPublic.mask hev
        have hside := congrArg EdgeRaoCoordPublic.side hev
        simp [edgeRaoLeftCoordPublic, hjS, hji] at hmask_ev hside
        have hcfalse : c.mask = false := Bool.eq_false_iff.mpr hmask
        have hevfalse : ev.2 = false := hmask_ev.trans hcfalse
        simp [hevfalse] at hside
        cases hcs : c.side with
        | none => simp [hcs] at hside
        | some s =>
            cases s with
            | inl x => simp [hcs] at hside
            | inr y =>
                simp [hcs] at hside
                exact hside

/-- At one coordinate, with Bob's target endpoint revealed: given the public data `c` (of positive
mass), the two endpoints `left e` and `right e` of the edge are conditionally independent. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightCoord_endpoint_condIndep_givenPublic
    (G : EdgeProjectionGame X Y A B E)
    {n : ℕ} (S : Finset (Fin n)) (i j : Fin n)
    (c : EdgeRaoCoordPublic G)
    (hc :
      (((G.q.prod edgeRaoFairBool).map (G.edgeRaoRightCoordPublic S i j)).p c ≠ 0)) :
    (((G.q.prod edgeRaoFairBool).map fun ev =>
      (G.edgeRaoRightCoordPublic S i j ev, (G.left ev.1, G.right ev.1))).condFst c) =
      ((((G.q.prod edgeRaoFairBool).map fun ev =>
        (G.edgeRaoRightCoordPublic S i j ev, G.left ev.1)).condFst c).bind fun x =>
          (((G.q.prod edgeRaoFairBool).map fun ev =>
            (G.edgeRaoRightCoordPublic S i j ev, G.right ev.1)).condFst c).map fun y =>
              (x, y)) := by
  classical
  by_cases hjS : j ∈ S
  · refine FDist.condFst_pair_eq_prod_of_left_determined
      (μ := G.q.prod edgeRaoFairBool)
      (Cvar := G.edgeRaoRightCoordPublic S i j)
      (Avar := fun ev : E × Bool => G.left ev.1)
      (Bvar := fun ev : E × Bool => G.right ev.1)
      c hc (match c.edge with | some e => G.left e | none => Classical.choice inferInstance) ?_
    intro ev hev
    have hedge := congrArg EdgeRaoCoordPublic.edge hev
    simp [edgeRaoRightCoordPublic, hjS] at hedge
    cases hce : c.edge with
    | none => simp [hce] at hedge
    | some e =>
        simp [hce] at hedge
        simp [hedge]
  · by_cases hji : j = i
    · refine FDist.condFst_pair_eq_prod_of_right_determined
        (μ := G.q.prod edgeRaoFairBool)
        (Cvar := G.edgeRaoRightCoordPublic S i j)
        (Avar := fun ev : E × Bool => G.left ev.1)
        (Bvar := fun ev : E × Bool => G.right ev.1)
        c hc
        (match c.targetRight with | some y => y | none => Classical.choice inferInstance) ?_
      intro ev hev
      have ht := congrArg EdgeRaoCoordPublic.targetRight hev
      simp [edgeRaoRightCoordPublic, hji] at ht
      cases hct : c.targetRight with
      | none => simp [hct] at ht
      | some y =>
          simp [hct] at ht
          exact ht
    · by_cases hmask : c.mask = true
      · refine FDist.condFst_pair_eq_prod_of_left_determined
          (μ := G.q.prod edgeRaoFairBool)
          (Cvar := G.edgeRaoRightCoordPublic S i j)
          (Avar := fun ev : E × Bool => G.left ev.1)
          (Bvar := fun ev : E × Bool => G.right ev.1)
          c hc
          (match c.side with
            | some (Sum.inl x) => x
            | _ => Classical.choice inferInstance) ?_
        intro ev hev
        have hmask_ev := congrArg EdgeRaoCoordPublic.mask hev
        have hside := congrArg EdgeRaoCoordPublic.side hev
        simp [edgeRaoRightCoordPublic, hjS, hji] at hmask_ev hside
        have hevtrue : ev.2 = true := hmask_ev.trans hmask
        simp [hevtrue] at hside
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
          (μ := G.q.prod edgeRaoFairBool)
          (Cvar := G.edgeRaoRightCoordPublic S i j)
          (Avar := fun ev : E × Bool => G.left ev.1)
          (Bvar := fun ev : E × Bool => G.right ev.1)
          c hc
          (match c.side with
            | some (Sum.inr y) => y
            | _ => Classical.choice inferInstance) ?_
        intro ev hev
        have hmask_ev := congrArg EdgeRaoCoordPublic.mask hev
        have hside := congrArg EdgeRaoCoordPublic.side hev
        simp [edgeRaoRightCoordPublic, hjS, hji] at hmask_ev hside
        have hcfalse : c.mask = false := Bool.eq_false_iff.mpr hmask
        have hevfalse : ev.2 = false := hmask_ev.trans hcfalse
        simp [hevfalse] at hside
        cases hcs : c.side with
        | none => simp [hcs] at hside
        | some s =>
            cases s with
            | inl x => simp [hcs] at hside
            | inr y =>
                simp [hcs] at hside
                exact hside

/-- With Alice's target endpoint revealed: given the coordinatewise public data `c` (of positive
mass), Alice's answers on `S` and Bob's answers on `S` are conditionally independent. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftCoordPublic_selectedAnswers_condIndep
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → EdgeRaoCoordPublic G)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map
      (fun evs j => G.edgeRaoLeftCoordPublic S i j (evs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
      (fun j => G.edgeRaoLeftCoordPublic S i j (evs j),
        (edgeRaoSelectedAliceFromLeftViews n σ S (fun j => G.left (evs j).1),
          edgeRaoSelectedBobFromRightViews n σ S (fun j => G.right (evs j).1)))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
        (fun j => G.edgeRaoLeftCoordPublic S i j (evs j),
          edgeRaoSelectedAliceFromLeftViews n σ S (fun j => G.left (evs j).1))).condFst c).bind
        fun a =>
          (((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
            (fun j => G.edgeRaoLeftCoordPublic S i j (evs j),
              edgeRaoSelectedBobFromRightViews n σ S (fun j => G.right (evs j).1))).condFst c).map
            fun b => (a, b)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
      (Cvar := fun j => G.edgeRaoLeftCoordPublic S i j)
      (Uvar := fun _ ev => G.left ev.1)
      (Vvar := fun _ ev => G.right ev.1)
      (Amap := edgeRaoSelectedAliceFromLeftViews n σ S)
      (Bmap := edgeRaoSelectedBobFromRightViews n σ S)
      (fun j cj hcj => G.edgeRaoLeftCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

/-- With Bob's target endpoint revealed: given the coordinatewise public data `c` (of positive
mass), Alice's answers on `S` and Bob's answers on `S` are conditionally independent. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightCoordPublic_selectedAnswers_condIndep
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → EdgeRaoCoordPublic G)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map
      (fun evs j => G.edgeRaoRightCoordPublic S i j (evs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
      (fun j => G.edgeRaoRightCoordPublic S i j (evs j),
        (edgeRaoSelectedAliceFromLeftViews n σ S (fun j => G.left (evs j).1),
          edgeRaoSelectedBobFromRightViews n σ S (fun j => G.right (evs j).1)))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
        (fun j => G.edgeRaoRightCoordPublic S i j (evs j),
          edgeRaoSelectedAliceFromLeftViews n σ S (fun j => G.left (evs j).1))).condFst c).bind
        fun a =>
          (((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
            (fun j => G.edgeRaoRightCoordPublic S i j (evs j),
              edgeRaoSelectedBobFromRightViews n σ S (fun j => G.right (evs j).1))).condFst c).map
            fun b => (a, b)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
      (Cvar := fun j => G.edgeRaoRightCoordPublic S i j)
      (Uvar := fun _ ev => G.left ev.1)
      (Vvar := fun _ ev => G.right ev.1)
      (Amap := edgeRaoSelectedAliceFromLeftViews n σ S)
      (Bmap := edgeRaoSelectedBobFromRightViews n σ S)
      (fun j cj hcj => G.edgeRaoRightCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

/-- With Alice's target endpoint revealed: given the coordinatewise public data `c` (of positive
mass), Alice's question vector and Bob's question vector are conditionally independent. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoLeftCoordPublic_views_condIndep
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → EdgeRaoCoordPublic G)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map
      (fun evs j => G.edgeRaoLeftCoordPublic S i j (evs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
      (fun j => G.edgeRaoLeftCoordPublic S i j (evs j),
        (fun j => G.left (evs j).1, fun j => G.right (evs j).1))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
        (fun j => G.edgeRaoLeftCoordPublic S i j (evs j),
          fun j => G.left (evs j).1)).condFst c).bind
        fun xs =>
          (((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
            (fun j => G.edgeRaoLeftCoordPublic S i j (evs j),
              fun j => G.right (evs j).1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
      (Cvar := fun j => G.edgeRaoLeftCoordPublic S i j)
      (Uvar := fun _ ev => G.left ev.1)
      (Vvar := fun _ ev => G.right ev.1)
      (Amap := id)
      (Bmap := id)
      (fun j cj hcj => G.edgeRaoLeftCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

/-- With Bob's target endpoint revealed: given the coordinatewise public data `c` (of positive
mass), Alice's question vector and Bob's question vector are conditionally independent. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoRightCoordPublic_views_condIndep
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (S : Finset (Fin n)) (i : Fin n)
    (c : Fin n → EdgeRaoCoordPublic G)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map
      (fun evs j => G.edgeRaoRightCoordPublic S i j (evs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
      (fun j => G.edgeRaoRightCoordPublic S i j (evs j),
        (fun j => G.left (evs j).1, fun j => G.right (evs j).1))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
        (fun j => G.edgeRaoRightCoordPublic S i j (evs j),
          fun j => G.left (evs j).1)).condFst c).bind
        fun xs =>
          (((FDist.pi (fun _ : Fin n => G.q.prod edgeRaoFairBool)).map fun evs =>
            (fun j => G.edgeRaoRightCoordPublic S i j (evs j),
              fun j => G.right (evs j).1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod edgeRaoFairBool)
      (Cvar := fun j => G.edgeRaoRightCoordPublic S i j)
      (Uvar := fun _ ev => G.left ev.1)
      (Vvar := fun _ ev => G.right ev.1)
      (Amap := id)
      (Bmap := id)
      (fun j cj hcj => G.edgeRaoRightCoord_endpoint_condIndep_givenPublic S i j cj hcj)
      c hc

end

end

end Games.Rao
