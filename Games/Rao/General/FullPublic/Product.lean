import Games.Rao.General.FullPublic.Basic

/-!
# Alice's and Bob's views are independent given the full public variable `R`

The modules in `Games.Rao.General.Variables` prove product laws for Alice's and Bob's question
vectors given `(X_i, R_{-i})`, `(Y_i, R_{-i})` or `((X_i, Y_i), R_{-i})`. Corollary 27 of Anup Rao,
*Parallel Repetition in Projection Games and a Concentration Bound*, is applied with the full
public variable `R`, and this file proves the corresponding facts for it: `R` is recorded
coordinatewise by `GeneralRaoCoordPublic` values, and given `R` the two question vectors are
independent (`generalRaoFull_views_condIndep_givenPublic`).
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

/-- The coordinate-`j` part of `R` computed from the coordinate's question pair and mask bit: the
mask bit, the question pair if `j ∈ S`, and otherwise the question of the side chosen by the mask
(Alice's if the bit is `true`). The target fields are `none`. -/
def _root_.Games.Game.generalRaoFullCoordPublic
    {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (qv : (X × Y) × Bool) : GeneralRaoCoordPublic X Y where
  mask := qv.2
  question := if j ∈ S then some qv.1 else none
  side :=
    if j ∈ S then none
    else if qv.2 then some (Sum.inl qv.1.1)
    else some (Sum.inr qv.1.2)
  targetLeft := none
  targetRight := none

/-- The coordinate-`j` part of a value `c` of `R`, as a `GeneralRaoCoordPublic` value (target
fields `none`). -/
def _root_.Games.Game.generalRaoFullCoordPublicOfPublic
    {n : ℕ} (c : GeneralRaoFullR X Y n) (j : Fin n) : GeneralRaoCoordPublic X Y where
  mask := c.mask j
  question := c.question j
  side := c.side j
  targetLeft := none
  targetRight := none

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] in
/-- The coordinatewise parts of a source sample `(q, v)` equal those of `c` if and only if the value
of `R` on `(q, v)` is `c`. -/
theorem _root_.Games.Game.generalRaoFullCoordPublic_eq_public_iff
    {n : ℕ} (S : Finset (Fin n))
    (c : GeneralRaoFullR X Y n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    (fun j => generalRaoFullCoordPublic S j (rv.1 j, rv.2 j)) =
        generalRaoFullCoordPublicOfPublic c ↔
      generalRaoFullPublicVar S rv = c := by
  cases c
  simp [generalRaoFullCoordPublic, generalRaoFullCoordPublicOfPublic,
    generalRaoFullPublicVar, generalRaoFullR, funext_iff]
  constructor
  · intro h
    exact ⟨fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2⟩
  · intro h j
    exact ⟨h.1 j, h.2.1 j, h.2.2 j⟩

omit [Nonempty A] [Nonempty B] in
/-- At one coordinate, given its part `c` of `R` (of positive probability), Alice's and Bob's
questions are independent. -/
theorem _root_.Games.Game.generalRaoFullCoord_endpoint_condIndep_givenPublic
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (c : GeneralRaoCoordPublic X Y)
    (hc :
      (((G.q.prod generalRaoFairBool).map (generalRaoFullCoordPublic S j)).p c ≠ 0)) :
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S j qv, (qv.1.1, qv.1.2))).condFst c) =
      ((((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S j qv, qv.1.1)).condFst c).bind fun x =>
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoFullCoordPublic S j qv, qv.1.2)).condFst c).map fun y =>
              (x, y)) := by
  classical
  by_cases hjS : j ∈ S
  · refine FDist.condFst_pair_eq_prod_of_left_determined
      (μ := G.q.prod generalRaoFairBool)
      (Cvar := generalRaoFullCoordPublic S j)
      (Avar := fun qv : (X × Y) × Bool => qv.1.1)
      (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
      c hc (match c.question with | some q => q.1 | none => G.generalRaoDefaultQuestion.1) ?_
    intro qv hqv
    have hquestion := congrArg GeneralRaoCoordPublic.question hqv
    simp [generalRaoFullCoordPublic, hjS] at hquestion
    cases hcq : c.question with
    | none => simp [hcq] at hquestion
    | some q =>
        simp [hcq] at hquestion
        simp [hquestion]
  · by_cases hmask : c.mask = true
    · refine FDist.condFst_pair_eq_prod_of_left_determined
        (μ := G.q.prod generalRaoFairBool)
        (Cvar := generalRaoFullCoordPublic S j)
        (Avar := fun qv : (X × Y) × Bool => qv.1.1)
        (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
        c hc
        (match c.side with
          | some (Sum.inl x) => x
          | _ => G.generalRaoDefaultQuestion.1) ?_
      intro qv hqv
      have hmask_qv := congrArg GeneralRaoCoordPublic.mask hqv
      have hside := congrArg GeneralRaoCoordPublic.side hqv
      simp [generalRaoFullCoordPublic, hjS] at hmask_qv hside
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
        (Cvar := generalRaoFullCoordPublic S j)
        (Avar := fun qv : (X × Y) × Bool => qv.1.1)
        (Bvar := fun qv : (X × Y) × Bool => qv.1.2)
        c hc
        (match c.side with
          | some (Sum.inr y) => y
          | _ => G.generalRaoDefaultQuestion.2) ?_
      intro qv hqv
      have hmask_qv := congrArg GeneralRaoCoordPublic.mask hqv
      have hside := congrArg GeneralRaoCoordPublic.side hqv
      simp [generalRaoFullCoordPublic, hjS] at hmask_qv hside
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
/-- For i.i.d. coordinates (question pair and mask bit), given all coordinatewise parts `c` of `R`,
Alice's and Bob's question vectors are independent. -/
theorem _root_.Games.Game.generalRaoFullCoordPublic_views_condIndep
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n))
    (c : Fin n → GeneralRaoCoordPublic X Y)
    (hc :
      ((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map
      (fun qvs j => generalRaoFullCoordPublic S j (qvs j))).p c ≠ 0) :
    (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
      (fun j => generalRaoFullCoordPublic S j (qvs j),
        (fun j => (qvs j).1.1, fun j => (qvs j).1.2))).condFst c) =
      ((((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
        (fun j => generalRaoFullCoordPublic S j (qvs j),
          fun j => (qvs j).1.1)).condFst c).bind
        fun xs =>
          (((FDist.pi (fun _ : Fin n => G.q.prod generalRaoFairBool)).map fun qvs =>
            (fun j => generalRaoFullCoordPublic S j (qvs j),
              fun j => (qvs j).1.2)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  exact
    FDist.pi_condFst_private_maps_eq_prod_of_local
      (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
      (Cvar := fun j => generalRaoFullCoordPublic S j)
      (Uvar := fun _ qv => qv.1.1)
      (Vvar := fun _ qv => qv.1.2)
      (Amap := id)
      (Bmap := id)
      (fun j cj hcj => G.generalRaoFullCoord_endpoint_condIndep_givenPublic S j cj hcj)
      c hc

omit [Nonempty A] [Nonempty B] in
/-- Given `R = c` (of positive probability), Alice's and Bob's question vectors are independent:
their joint law given `R = c` is the product of the two marginal laws given `R = c`. -/
theorem _root_.Games.Game.generalRaoFull_views_condIndep_givenPublic
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n))
    (c : GeneralRaoFullR X Y n)
    (hc : ((G.generalRaoSource n).map (generalRaoFullPublicVar S)).p c ≠ 0) :
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoFullPublicVar S rv, (qx rv.1, qy rv.1))).condFst c) =
      ((((G.generalRaoSource n).map fun rv =>
        (generalRaoFullPublicVar S rv, qx rv.1)).condFst c).bind fun xs =>
          (((G.generalRaoSource n).map fun rv =>
            (generalRaoFullPublicVar S rv, qy rv.1)).condFst c).map
            fun ys => (xs, ys)) := by
  classical
  let μ : FDist (Fin n → (X × Y) × Bool) :=
    FDist.pi fun _ : Fin n => G.q.prod generalRaoFairBool
  let pack : (Fin n → (X × Y) × Bool) → (Fin n → X × Y) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoFullR X Y n :=
    generalRaoFullPublicVar S
  let Cvec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoFullCoordPublic S j (z j)
  let cvec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoFullCoordPublicOfPublic c
  let Uvar : (Fin n → (X × Y) × Bool) → Fin n → X := fun z j => (z j).1.1
  let Vvar : (Fin n → (X × Y) × Bool) → Fin n → Y := fun z j => (z j).1.2
  have hsource : G.generalRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.generalRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (generalRaoFullCoordPublic_eq_public_iff S c (pack z)).symm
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
    exact G.generalRaoFullCoordPublic_views_condIndep n S cvec hcvec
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
