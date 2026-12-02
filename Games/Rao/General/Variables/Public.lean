import Games.Rao.General.Variables.ConditionalIndependence

/-!
# Rao's conditioning variables as functions of the source

This file defines the three conditioning variables of the general Rao construction as functions
of the question/mask source: the Alice-side variable `(X_i, R_{-i})`, the Bob-side variable
`(Y_i, R_{-i})` and the full-target variable `((X_i, Y_i), R_{-i})`. It shows that each is
equivalent to the coordinatewise data of
`Games.Rao.General.Variables.ConditionalIndependence` (`GeneralRaoCoordPublic`), so that the
coordinatewise conditional-independence results apply to them, and that the source is the
product over coordinates of one-coordinate question/mask pairs.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- Rao's independent question/mask source is the coordinatewise product of one-coordinate
question/mask pairs, repacked as a pair of vectors. -/
theorem _root_.Games.Game.generalRaoSource_eq_pi_pair
    (G : Game X Y A B) (n : ℕ) :
    G.generalRaoSource n =
      (FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map
        (fun z : Fin n → (X × Y) × Bool => (fun i => (z i).1, fun i => (z i).2)) := by
  classical
  apply FDist.ext
  intro rv
  rw [G.generalRaoSource_apply_pointwise]
  rw [FDist.map_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single (fun i : Fin n => (rv.1 i, rv.2 i))]
  · rw [FDist.pi_apply]
    simp_rw [FDist.prod_apply]
    rw [Finset.prod_mul_distrib]
    simp
  · intro z _hz hz
    have hneq : (fun i => (z i).1, fun i => (z i).2) ≠ rv := by
      intro hp
      apply hz
      funext i
      exact Prod.ext (congrFun (Prod.ext_iff.mp hp).1 i)
        (congrFun (Prod.ext_iff.mp hp).2 i)
    simp [hneq]
  · intro hmem
    simp at hmem

omit [DecidableEq X] [DecidableEq Y] in
/-- Rao's Alice-side conditioning variable `(X_i, R_{-i})`: Alice's target question together
with `R_{-i}`. -/
def _root_.Games.Game.generalRaoLeftPublicVar
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) : X × GeneralRaoR X Y n :=
  (qx rv.1 i, generalRaoR n S i rv.1 rv.2)

omit [DecidableEq X] [DecidableEq Y] in
/-- Rao's Bob-side conditioning variable `(Y_i, R_{-i})`: Bob's target question together with
`R_{-i}`. -/
def _root_.Games.Game.generalRaoRightPublicVar
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) : Y × GeneralRaoR X Y n :=
  (qy rv.1 i, generalRaoR n S i rv.1 rv.2)

omit [DecidableEq X] [DecidableEq Y] in
/-- Rao's full-target conditioning variable `((X_i, Y_i), R_{-i})`: the target question pair
together with `R_{-i}`. -/
def _root_.Games.Game.generalRaoPairPublicVar
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) : (X × Y) × GeneralRaoR X Y n :=
  (rv.1 i, generalRaoR n S i rv.1 rv.2)

omit [DecidableEq X] [DecidableEq Y] in
/-- The coordinate-`j` data determined by a value `c = (x, r)` of `(X_i, R_{-i})`: the
coordinate-`j` part of `r`, plus `x` when `j = i`. -/
def _root_.Games.Game.generalRaoLeftCoordPublicOfPublic
    {n : ℕ} (i : Fin n)
    (c : X × GeneralRaoR X Y n) (j : Fin n) : GeneralRaoCoordPublic X Y where
  mask := c.2.mask j
  question := c.2.question j
  side := c.2.side j
  targetLeft := if j = i then some c.1 else none
  targetRight := none

omit [DecidableEq X] [DecidableEq Y] in
/-- The coordinate-`j` data determined by a value `c = (y, r)` of `(Y_i, R_{-i})`: the
coordinate-`j` part of `r`, plus `y` when `j = i`. -/
def _root_.Games.Game.generalRaoRightCoordPublicOfPublic
    {n : ℕ} (i : Fin n)
    (c : Y × GeneralRaoR X Y n) (j : Fin n) : GeneralRaoCoordPublic X Y where
  mask := c.2.mask j
  question := c.2.question j
  side := c.2.side j
  targetLeft := none
  targetRight := if j = i then some c.1 else none

omit [DecidableEq X] [DecidableEq Y] in
/-- The coordinate-`j` conditioning data on both sides, computed from the coordinate's
`(question, mask)` pair: the coordinate-`j` part of Rao's variable `R`, plus both target questions
when `j` is the target coordinate `i`. -/
def _root_.Games.Game.generalRaoPairCoordPublic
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
  targetRight := if j = i then some qv.1.2 else none

omit [DecidableEq X] [DecidableEq Y] in
/-- The coordinate-`j` data determined by a value `c = (xy, r)` of `((X_i, Y_i), R_{-i})`: the
coordinate-`j` part of `r`, plus both questions of `xy` when `j = i`. -/
def _root_.Games.Game.generalRaoPairCoordPublicOfPublic
    {n : ℕ} (i : Fin n)
    (c : (X × Y) × GeneralRaoR X Y n) (j : Fin n) : GeneralRaoCoordPublic X Y where
  mask := c.2.mask j
  question := c.2.question j
  side := c.2.side j
  targetLeft := if j = i then some c.1.1 else none
  targetRight := if j = i then some c.1.2 else none

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] in
/-- Extensionality for `GeneralRaoR`, stated in pointwise form for recoding proofs. -/
theorem _root_.Games.Game.generalRaoR_ext_apply
    {n : ℕ} {r s : GeneralRaoR X Y n}
    (hmask : ∀ j, r.mask j = s.mask j)
    (hquestion : ∀ j, r.question j = s.question j)
    (hside : ∀ j, r.side j = s.side j) :
    r = s := by
  cases r
  cases s
  simp only [GeneralRaoR.mk.injEq] at hmask hquestion hside ⊢
  exact ⟨funext hmask, funext hquestion, funext hside⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- For a source point, the coordinatewise Alice-side data equals the recoding of `c` if and only
if `(X_i, R_{-i}) = c`. -/
theorem _root_.Games.Game.generalRaoLeftCoordPublic_eq_public_iff
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : X × GeneralRaoR X Y n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    (fun j => generalRaoLeftCoordPublic S i j (rv.1 j, rv.2 j)) =
        generalRaoLeftCoordPublicOfPublic i c ↔
      generalRaoLeftPublicVar S i rv = c := by
  simp [generalRaoLeftCoordPublic, generalRaoLeftCoordPublicOfPublic, generalRaoLeftPublicVar,
    generalRaoR, qx, Prod.ext_iff, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hi := (h i).2.2.2
      simp at hi
      exact hi
    · exact generalRaoR_ext_apply
        (fun j => (h j).1)
        (fun j => (h j).2.1)
        (fun j => (h j).2.2.1)
  · intro h j
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun (congrArg GeneralRaoR.mask h.2) j
    · exact congrFun (congrArg GeneralRaoR.question h.2) j
    · exact congrFun (congrArg GeneralRaoR.side h.2) j
    · by_cases hji : j = i
      · subst j
        simp [h.1]
      · simp [hji]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- For a source point, the coordinatewise Bob-side data equals the recoding of `c` if and only
if `(Y_i, R_{-i}) = c`. -/
theorem _root_.Games.Game.generalRaoRightCoordPublic_eq_public_iff
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : Y × GeneralRaoR X Y n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    (fun j => generalRaoRightCoordPublic S i j (rv.1 j, rv.2 j)) =
        generalRaoRightCoordPublicOfPublic i c ↔
      generalRaoRightPublicVar S i rv = c := by
  simp [generalRaoRightCoordPublic, generalRaoRightCoordPublicOfPublic, generalRaoRightPublicVar,
    generalRaoR, qy, Prod.ext_iff, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hi := (h i).2.2.2
      simp at hi
      exact hi
    · exact generalRaoR_ext_apply
        (fun j => (h j).1)
        (fun j => (h j).2.1)
        (fun j => (h j).2.2.1)
  · intro h j
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun (congrArg GeneralRaoR.mask h.2) j
    · exact congrFun (congrArg GeneralRaoR.question h.2) j
    · exact congrFun (congrArg GeneralRaoR.side h.2) j
    · by_cases hji : j = i
      · subst j
        simp [h.1]
      · simp [hji]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- For a source point, the coordinatewise full-target data equals the recoding of `c` if and only
if `((X_i, Y_i), R_{-i}) = c`. -/
theorem _root_.Games.Game.generalRaoPairCoordPublic_eq_public_iff
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : (X × Y) × GeneralRaoR X Y n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    (fun j => generalRaoPairCoordPublic S i j (rv.1 j, rv.2 j)) =
        generalRaoPairCoordPublicOfPublic i c ↔
      generalRaoPairPublicVar S i rv = c := by
  simp [generalRaoPairCoordPublic, generalRaoPairCoordPublicOfPublic, generalRaoPairPublicVar,
    generalRaoR, Prod.ext_iff, funext_iff]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hi := (h i).2.2.2.1
      simp at hi
      exact hi
    · have hi := (h i).2.2.2.2
      simp at hi
      exact hi
    · exact generalRaoR_ext_apply
        (fun j => (h j).1)
        (fun j => (h j).2.1)
        (fun j => (h j).2.2.1)
  · intro h j
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact congrFun (congrArg GeneralRaoR.mask h.2) j
    · exact congrFun (congrArg GeneralRaoR.question h.2) j
    · exact congrFun (congrArg GeneralRaoR.side h.2) j
    · by_cases hji : j = i
      · subst j
        simp [h.1.1]
      · simp [hji]
    · by_cases hji : j = i
      · subst j
        simp [h.1.2]
      · simp [hji]

end

end

end Games.Rao
