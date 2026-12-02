import Games.Rao.General.Variables.Basic

/-!
# The won-set event in general Rao fibers

For arbitrary games, once Rao's variable `R_{-i}` and Alice's selected answers on `S` are fixed,
the event that the repeated strategy wins every coordinate of `S` is a condition on Bob's question
vector alone (`generalRaoBobWinsGivenAliceSelected`): `R_{-i}` records both questions on the
selected coordinates. This description of the event is used in the product-law step of the proof
of Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration Bound*.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

/-- The win condition on `S` with Alice's selected answers fixed to `a`: for every `j ∈ S`, the
question pair recorded in `r` at `j`, Alice's answer `a j` and Bob's answer `σ.2 ys j` are accepted
by the verifier (and `r` records a question pair at `j`). -/
def _root_.Games.Game.generalRaoBobWinsGivenAliceSelected
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (a : SelectedAnswers A S)
    (r : GeneralRaoR X Y n)
    (ys : Fin n → Y) : Prop :=
  ∀ j : Fin n, ∀ hj : j ∈ S,
    match r.question j with
    | some xy => G.accept xy.1 xy.2 (a ⟨j, hj⟩) (σ.2 ys j)
    | none => False

omit [DecidableEq X] [DecidableEq Y] in
/-- Winning the selected coordinates at a source point is equivalent to the Bob-side predicate
for Alice's answers and the variable `R_{-i}` computed from the same point. -/
theorem _root_.Games.Game.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_self
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    G.rawWinsOn n σ S q ↔
      G.generalRaoBobWinsGivenAliceSelected σ S
        (selectedAliceAnswers σ S q) (generalRaoR n S i q v) (qy q) := by
  constructor
  · intro hW j hj
    have hcoord := hW j hj
    simpa [generalRaoBobWinsGivenAliceSelected, generalRaoR, selectedAliceAnswers,
      rawCoordinateWins, wins, qx, qy, hj] using hcoord
  · intro hW j hj
    have hcoord := hW j hj
    simpa [generalRaoBobWinsGivenAliceSelected, generalRaoR, selectedAliceAnswers,
      rawCoordinateWins, wins, qx, qy, hj] using hcoord

omit [DecidableEq X] [DecidableEq Y] in
/-- Fixed `(A,R_{-i})` version of
`rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_self`. -/
theorem _root_.Games.Game.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_eq
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool)
    (a : SelectedAnswers A S) (r : GeneralRaoR X Y n)
    (ha : selectedAliceAnswers σ S q = a)
    (hr : generalRaoR n S i q v = r) :
    G.rawWinsOn n σ S q ↔
      G.generalRaoBobWinsGivenAliceSelected σ S a r (qy q) := by
  rw [← ha, ← hr]
  exact G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_self σ S i q v

omit [DecidableEq X] [DecidableEq Y] in
/-- If the Rao sample built from `(q, v)` has `(A, R_{-i}) = ζ`, then winning `S` at `q` is
equivalent to the Bob-side predicate for `ζ`. -/
theorem _root_.Games.Game.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_arMinus_eq
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool)
    (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hζ : generalRaoARMinusOfSample (G.generalRaoSample n σ S i q v) = ζ) :
    G.rawWinsOn n σ S q ↔
      G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy q) := by
  have ha : selectedAliceAnswers σ S q = ζ.1 := by
    simpa [generalRaoARMinusOfSample, generalRaoSample] using congrArg Prod.fst hζ
  have hr : generalRaoR n S i q v = ζ.2 := by
    simpa [generalRaoARMinusOfSample, generalRaoSample] using congrArg Prod.snd hζ
  exact G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_eq σ S i q v ζ.1 ζ.2 ha hr

omit [DecidableEq X] [DecidableEq Y] in
/-- Event-level form: imposing a fixed `A R_{-i}` value and winning on `S` is the same as
imposing that fixed value and the Bob-side won-set predicate determined by it. -/
theorem _root_.Games.Game.generalRaoARMinus_eq_and_rawWinsOn_iff_bobWinsGivenAliceSelected
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    generalRaoARMinusOfSample (G.generalRaoSample n σ S i q v) = ζ ∧
        G.rawWinsOn n σ S q ↔
      generalRaoARMinusOfSample (G.generalRaoSample n σ S i q v) = ζ ∧
        G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 (qy q) := by
  constructor
  · rintro ⟨hζ, hW⟩
    exact ⟨hζ,
      (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_arMinus_eq
        σ S i q v ζ hζ).mp hW⟩
  · rintro ⟨hζ, hW⟩
    exact ⟨hζ,
      (G.rawWinsOn_iff_generalRaoBobWinsGivenAliceSelected_of_arMinus_eq
        σ S i q v ζ hζ).mpr hW⟩

end

end

end Games.Rao
