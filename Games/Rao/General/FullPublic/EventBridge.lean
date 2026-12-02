import Games.Rao.General.FullPublic.Basic
import Games.Rao.General.Variables.WinEvent

/-!
# The event `W_S` inside a fiber of the full public variable `R`

On the fiber `R = r`, once Alice's answers `a` on `S` are fixed, the event `W_S` of winning on `S`
coincides with the predicate `generalRaoBobWinsGivenAliceSelected` on Bob's questions, taken at the
erased value `r.erase i`.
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
/-- On a source sample with `R = r` and Alice's answers on `S` equal to `a`, Bob's win predicate for
`a` and `r.erase i` holds if and only if the players win on `S`. -/
theorem _root_.Games.Game.generalRaoFullPublic_aliceAnswer_bobWins_iff_rawWinsOn
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (r : GeneralRaoFullR X Y n)
    (a : SelectedAnswers A S)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    generalRaoFullPublicVar (X := X) (Y := Y) S rv = r ∧
        generalRaoSelectedAliceVar σ S rv = a ∧
        G.generalRaoBobWinsGivenAliceSelected σ S a (r.erase i) (qy rv.1) ↔
      generalRaoFullPublicVar (X := X) (Y := Y) S rv = r ∧
        generalRaoSelectedAliceVar σ S rv = a ∧
        G.rawWinsOn n σ S rv.1 := by
  constructor
  · rintro ⟨hr, haVar, hbob⟩
    have ha : selectedAliceAnswers σ S rv.1 = a := by
      simpa [generalRaoSelectedAliceVar] using haVar
    have hfullErase : (generalRaoFullR (X := X) (Y := Y) n S rv.1 rv.2).erase i =
        r.erase i := by
      simpa [generalRaoFullPublicVar] using
        congrArg (fun r' : GeneralRaoFullR X Y n => r'.erase i) hr
    have hrErase : generalRaoR n S i rv.1 rv.2 = r.erase i := by
      rw [generalRaoFullR_erase_eq_generalRaoR] at hfullErase
      exact hfullErase
    have hW : G.rawWinsOn n σ S rv.1 :=
      (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_eq
        σ S i rv.1 rv.2 a (r.erase i) ha hrErase).mpr hbob
    exact ⟨hr, haVar, hW⟩
  · rintro ⟨hr, haVar, hW⟩
    have ha : selectedAliceAnswers σ S rv.1 = a := by
      simpa [generalRaoSelectedAliceVar] using haVar
    have hfullErase : (generalRaoFullR (X := X) (Y := Y) n S rv.1 rv.2).erase i =
        r.erase i := by
      simpa [generalRaoFullPublicVar] using
        congrArg (fun r' : GeneralRaoFullR X Y n => r'.erase i) hr
    have hrErase : generalRaoR n S i rv.1 rv.2 = r.erase i := by
      rw [generalRaoFullR_erase_eq_generalRaoR] at hfullErase
      exact hfullErase
    have hbob :
        G.generalRaoBobWinsGivenAliceSelected σ S a (r.erase i) (qy rv.1) :=
      (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_eq
        σ S i rv.1 rv.2 a (r.erase i) ha hrErase).mp hW
    exact ⟨hr, haVar, hbob⟩

end

end

end Games.Rao
