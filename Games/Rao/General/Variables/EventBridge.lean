import Games.Rao.General.Variables.PairConditioning

/-!
# Fixed-answer fibers of `((X_i, Y_i), R_{-i})` and the won-set conditioned fibers

This file proves a pointwise equivalence of events in Rao's general-game construction: fixing
`((X_i, Y_i), R_{-i})`, fixing Alice's selected answers, and imposing the Bob-side win predicate is
the same as winning the selected coordinates `S` (`rawWinsOn`) with
`((X_i, Y_i), A, R_{-i})` taking the corresponding value. It converts the product law in a fixed
fiber of `((X_i, Y_i), R_{-i})` into a product law under the source conditioned on winning `S`.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- `((X_i, Y_i), R_{-i}) = (xy, ζ.2)`, Alice's selected answers equal `ζ.1`, and the Bob-side win
predicate holds if and only if the selected coordinates are won and
`((X_i, Y_i), (A, R_{-i})) = (xy, ζ)`. -/
theorem _root_.Games.Game.generalRaoPairPublic_aliceAnswer_bobWins_iff_rawWinsOn_coordPair_arMinus
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (xy : X × Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    generalRaoPairPublicVar S i rv = (xy, ζ.2) ∧
        (generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 ∧
          G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1)) ↔
      G.rawWinsOn n σ S rv.1 ∧
        (rv.1 i, generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)) =
          (xy, ζ) := by
  constructor
  · rintro ⟨hpublic, hanswer, hbob⟩
    have hxy : rv.1 i = xy := by
      simpa [generalRaoPairPublicVar] using congrArg Prod.fst hpublic
    have hr : generalRaoR n S i rv.1 rv.2 = ζ.2 := by
      simpa [generalRaoPairPublicVar] using congrArg Prod.snd hpublic
    have ha : selectedAliceAnswers σ S rv.1 = ζ.1 := by
      simpa [generalRaoSelectedAliceFromLeftViews, selectedAliceAnswers] using hanswer
    have hW : G.rawWinsOn n σ S rv.1 :=
      (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_eq
        σ S i rv.1 rv.2 ζ.1 ζ.2 ha hr).mpr hbob
    have har :
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ := by
      exact Prod.ext
        (by simpa [generalRaoARMinusOfSample, generalRaoSample] using ha)
        (by simpa [generalRaoARMinusOfSample, generalRaoSample] using hr)
    exact ⟨hW, Prod.ext hxy har⟩
  · rintro ⟨hW, hfine⟩
    have hxy : rv.1 i = xy := (Prod.ext_iff.mp hfine).1
    have har :
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ :=
      (Prod.ext_iff.mp hfine).2
    have ha : generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = ζ.1 := by
      have ha' : selectedAliceAnswers σ S rv.1 = ζ.1 := by
        simpa [generalRaoARMinusOfSample, generalRaoSample] using congrArg Prod.fst har
      simpa [generalRaoSelectedAliceFromLeftViews, selectedAliceAnswers] using ha'
    have hr : generalRaoR n S i rv.1 rv.2 = ζ.2 := by
      simpa [generalRaoARMinusOfSample, generalRaoSample] using congrArg Prod.snd har
    have hpublic : generalRaoPairPublicVar S i rv = (xy, ζ.2) := by
      exact Prod.ext
        (by simpa [generalRaoPairPublicVar] using hxy)
        (by simpa [generalRaoPairPublicVar] using hr)
    have hbob :
        G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy rv.1) :=
      (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_arMinus_eq
        σ S i rv.1 rv.2 ζ har).mp hW
    exact ⟨hpublic, ha, hbob⟩

end

end

end Games.Rao
