import Games.Rao.General.Variables.PublicFiberMass

/-!
# The full public variable `R`

In Section 6.2 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*,
`R` consists of the mask bits `V`, the question pairs on the won coordinates `S`, and for every
other coordinate one of the two questions, chosen by the mask; `R_{-i}` removes coordinate `i`.
`GeneralRaoR` is the formal `R_{-i}`. This file defines the full variable `R` (`GeneralRaoFullR`),
proves that erasing coordinate `i` from it gives `GeneralRaoR`, and sets up the fiber masses of the
event `W_S` over the values of `(R, A_S)`, where `A_S` is Alice's answers on `S`. The last theorem,
`avgOutside_generalRaoFullPublic_kernel_tv_le_of_density`, specializes the selected-answer
tensorization estimate to these fibers.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

local instance _root_.Games.Game.generalRaoFullPublicSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] in
local instance _root_.Games.Game.generalRaoFullPublicSelectedAnswersNonempty
    [Nonempty A] {n : ℕ} (S : Finset (Fin n)) : Nonempty (SelectedAnswers A S) :=
  ⟨fun _ => Classical.choice inferInstance⟩

/-- The full public variable `R`: the mask `V`, the question pair at each coordinate of `S`
(`none` elsewhere), and at each coordinate outside `S` the question of the side chosen by the mask
(`none` on `S`). -/
structure _root_.Games.Game.GeneralRaoFullR (X : Type uX) (Y : Type uY) (n : ℕ) where
  mask : Fin n → Bool
  question : Fin n → Option (X × Y)
  side : Fin n → Option (X ⊕ Y)
deriving Fintype, DecidableEq

/-- The value of `R` for the question vector `q` and the mask `v`: outside `S` it records Alice's
question where `v j = true` and Bob's question where `v j = false`. -/
def _root_.Games.Game.generalRaoFullR
    (n : ℕ) (S : Finset (Fin n))
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    GeneralRaoFullR X Y n where
  mask := v
  question := fun j => if j ∈ S then some (q j) else none
  side := fun j =>
    if j ∈ S then none
    else if v j then some (Sum.inl (qx q j))
    else some (Sum.inr (qy q j))

section

/-- `R_{-i}`: the full variable `R` with the revealed question at coordinate `i` erased (the mask
is kept). -/
def _root_.Games.Game.GeneralRaoFullR.erase
    {n : ℕ} (r : GeneralRaoFullR X Y n) (i : Fin n) : GeneralRaoR X Y n where
  mask := r.mask
  question := r.question
  side := fun j => if j = i then none else r.side j

end

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- Erasing coordinate `i` from the full public variable gives the `R_{-i}` variable
`generalRaoR`. -/
theorem _root_.Games.Game.generalRaoFullR_erase_eq_generalRaoR
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (q : Fin n → X × Y) (v : Fin n → Bool) :
    (generalRaoFullR (X := X) (Y := Y) n S q v).erase i =
      generalRaoR n S i q v := by
  simp [GeneralRaoFullR.erase, generalRaoR, generalRaoFullR, funext_iff]
  intro j
  by_cases hji : j = i
  · simp [hji]
  · by_cases hjS : j ∈ S
    · simp [hji, hjS]
    · simp [hji, hjS]

/-- `R` as a function of the source sample `(q, v)` (question vector and mask). -/
def _root_.Games.Game.generalRaoFullPublicVar
    {n : ℕ} (S : Finset (Fin n))
    (rv : (Fin n → X × Y) × (Fin n → Bool)) : GeneralRaoFullR X Y n :=
  generalRaoFullR n S rv.1 rv.2

/-- For each value `r` of `R` and each value `a` of Alice's answers on `S`, the conditional
probability, given `R = r`, that Alice answers `a` on `S` and the event `W_S` (winning on `S`)
occurs. -/
def _root_.Games.Game.generalRaoFullPublicFiberMass
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    GeneralRaoFullR X Y n → SelectedAnswers A S → NNReal :=
  FDist.publicEventFiberMass
    (G.generalRaoSource n)
    (generalRaoFullPublicVar (X := X) (Y := Y) S)
    (generalRaoSelectedAliceVar σ S)
    (G.generalRaoSourceWinEvent σ S)

/-- The total fiber mass of `W_S` over `(R, A_S)` is `Pr[W_S]`. -/
theorem _root_.Games.Game.generalRaoFullPublicFiberMass_eventMassNNReal_eq_rawWinsOnProbNNReal
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    FDist.publicFiberEventMassNNReal
        ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
        (G.generalRaoFullPublicFiberMass n σ S) =
      G.rawWinsOnProbNNReal n σ S := by
  classical
  calc
    FDist.publicFiberEventMassNNReal
        ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
        (G.generalRaoFullPublicFiberMass n σ S)
        =
      (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) := by
        simpa [generalRaoFullPublicFiberMass] using
          FDist.publicEventFiberMass_eventMassNNReal_eq_probNNReal
            (G.generalRaoSource n)
            (generalRaoFullPublicVar (X := X) (Y := Y) S)
            (generalRaoSelectedAliceVar σ S)
            (G.generalRaoSourceWinEvent σ S)
    _ = G.rawWinsOnProbNNReal n σ S := by
        exact G.generalRaoSourceWinEvent_probNNReal n σ S

/-- Real-valued version of
`generalRaoFullPublicFiberMass_eventMassNNReal_eq_rawWinsOnProbNNReal`. -/
theorem _root_.Games.Game.generalRaoFullPublicFiberMass_eventMass_eq_rawWinsOnProb
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    FDist.publicFiberEventMass
        ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
        (G.generalRaoFullPublicFiberMass n σ S) =
      G.rawWinsOnProb n σ S := by
  unfold rawWinsOnProb
  rw [← FDist.publicFiberEventMassNNReal_coe]
  rw [G.generalRaoFullPublicFiberMass_eventMassNNReal_eq_rawWinsOnProbNNReal n σ S]

/-- If Alice's answer alphabet has at most `2^c` elements, then for every value of `R` at most
`2^{c·|S|}` values of `A_S` have positive fiber mass. -/
theorem _root_.Games.Game.generalRaoFullPublicFiberMass_support_card_le_pow2_card_mul
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {c : ℝ}
    (hA : AnswerAlphabetBound A c)
    (r : GeneralRaoFullR X Y n) :
    (Fintype.card
      {a : SelectedAnswers A S //
        G.generalRaoFullPublicFiberMass n σ S r a ≠ 0} : ℝ) ≤
      pow2 (c * (S.card : ℝ)) := by
  exact selectedAnswers_subtype_card_le_pow2_card_mul S hA _

/-- If `Pr[W_S] ≠ 0`, the total fiber mass of `W_S` over `(R, A_S)` is nonzero. -/
theorem _root_.Games.Game.generalRaoFullPublicFiberMass_eventMassNNReal_ne_zero
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    FDist.publicFiberEventMassNNReal
        ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
        (G.generalRaoFullPublicFiberMass n σ S) ≠ 0 := by
  rw [G.generalRaoFullPublicFiberMass_eventMassNNReal_eq_rawWinsOnProbNNReal n σ S]
  exact hS

/-- The posterior law of `(R, A_S)` given `W_S`, computed from the fiber masses, is the law of
`(R, A_S)` under the source conditioned on `W_S`. -/
theorem _root_.Games.Game.generalRaoFullPublicFiberPosteriorFull_eq_conditionedSource_map
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0)
    (hE :
      FDist.publicFiberEventMassNNReal
          ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
          (G.generalRaoFullPublicFiberMass n σ S) ≠ 0) :
    FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
        (G.generalRaoFullPublicFiberMass n σ S)
        hE =
      ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        fun rv =>
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
            generalRaoSelectedAliceVar σ S rv) := by
  classical
  simpa [generalRaoFullPublicFiberMass] using
    FDist.publicFiberPosteriorFull_eq_cond_map_publicEventFiberMass
      (G.generalRaoSource n)
      (generalRaoFullPublicVar (X := X) (Y := Y) S)
      (generalRaoSelectedAliceVar σ S)
      (G.generalRaoSourceWinEvent σ S)
      hW hE

/-- Erasing coordinate `i` from the full-`R` public-fiber posterior gives the `R_{-i}`
public-fiber posterior. -/
theorem _root_.Games.Game.generalRaoFullPublicFiberPosteriorFull_erase_eq_arMinusPosteriorFull
    (G : Game X Y A B) [Nonempty A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0)
    (hEFull :
      FDist.publicFiberEventMassNNReal
          ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
          (G.generalRaoFullPublicFiberMass n σ S) ≠ 0)
    (hEMinus :
      FDist.publicFiberEventMassNNReal
          ((G.generalRaoSource n).map
            (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
          (G.generalRaoARMinusPublicFiberMass n σ S i) ≠ 0) :
    (FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
        (G.generalRaoFullPublicFiberMass n σ S)
        hEFull).map (fun x => (x.1.erase i, x.2)) =
      FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map
          (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i)
        hEMinus := by
  classical
  calc
    (FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
        (G.generalRaoFullPublicFiberMass n σ S)
        hEFull).map (fun x => (x.1.erase i, x.2)) =
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        fun rv =>
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
            generalRaoSelectedAliceVar σ S rv)).map
        (fun x => (x.1.erase i, x.2)) := by
        exact congrArg (fun ν => ν.map (fun x => (x.1.erase i, x.2)))
          (G.generalRaoFullPublicFiberPosteriorFull_eq_conditionedSource_map
            n σ S hW hEFull)
    _ =
      ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        fun rv =>
          (generalRaoARMinusPublicVar (X := X) (Y := Y) S i rv,
            generalRaoSelectedAliceVar σ S rv) := by
        rw [FDist.map_map]
        congr 1
        funext rv
        simp [generalRaoFullPublicVar, generalRaoARMinusPublicVar,
          generalRaoFullR_erase_eq_generalRaoR]
    _ =
      FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map
          (generalRaoARMinusPublicVar (X := X) (Y := Y) S i))
        (G.generalRaoARMinusPublicFiberMass n σ S i)
        hEMinus := by
        rw [G.generalRaoARMinusPublicFiberPosteriorFull_eq_conditionedSource_map
          n σ S i hW hEMinus]

/-- Tensorization over the fibers of `(R, A_S)` with event `W_S` (the case of Lemma 15, where no
heavy set is removed).

Assume `S` is not everything, Alice's answer alphabet has at most `2^c` elements, `0 ≤ β`,
`2^{-d} ≤ Pr[W_S]` and `c·|S| + d ≤ β²(n - |S|)`. If on every fiber `x` of positive mass the sum
over `i ∉ S` of `TV(K x i, L x i)` is at most `√((n - |S|) · log₂(1 / mass x))` (the hypothesis
`hfiber`, supplied by `Games.Rao.General.FullPublic.Corollary27`), then the average over `i ∉ S` of
the TV distance between the two joint laws of `(R, A_S)` given `W_S` followed by `Kfull` or `Lfull`
is at most `β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoFullPublic_kernel_tv_le_of_density
    (G : Game X Y A B) [Nonempty A]
    {α : Type*} [Fintype α]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (K L :
      {x : GeneralRaoFullR X Y n × SelectedAnswers A S //
        G.generalRaoFullPublicFiberMass n σ S x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist α)
    (Kfull Lfull : GeneralRaoFullR X Y n × SelectedAnswers A S → Fin n → FDist α)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense : pow2 (-d) ≤ G.rawWinsOnProb n σ S)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ))
    (hfiber :
      ∀ x : {x : GeneralRaoFullR X Y n × SelectedAnswers A S //
          G.generalRaoFullPublicFiberMass n σ S x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((outsideCard S : ℝ) *
            log2 ((((G.generalRaoFullPublicFiberMass n σ S
              x.1.1 x.1.2 : NNReal) : ℝ))⁻¹)))
    (hK : ∀ x : {x : GeneralRaoFullR X Y n × SelectedAnswers A S //
        G.generalRaoFullPublicFiberMass n σ S x.1 x.2 ≠ 0},
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        Kfull x.1 i.1 = K x i)
    (hL : ∀ x : {x : GeneralRaoFullR X Y n × SelectedAnswers A S //
        G.generalRaoFullPublicFiberMass n σ S x.1 x.2 ≠ 0},
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        Lfull x.1 i.1 = L x i) :
    avgOutside S
      (fun i =>
        FDist.tv
          ((FDist.publicFiberPosteriorFull
              ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
              (G.generalRaoFullPublicFiberMass n σ S)
              (G.generalRaoFullPublicFiberMass_eventMassNNReal_ne_zero n σ S hS)).bind fun x =>
            (Kfull x i).map fun a => (x, a))
          ((FDist.publicFiberPosteriorFull
              ((G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S))
              (G.generalRaoFullPublicFiberMass n σ S)
              (G.generalRaoFullPublicFiberMass_eventMassNNReal_ne_zero n σ S hS)).bind fun x =>
            (Lfull x i).map fun a => (x, a)))
      ≤ β := by
  classical
  let η : FDist (GeneralRaoFullR X Y n) :=
    (G.generalRaoSource n).map (generalRaoFullPublicVar (X := X) (Y := Y) S)
  let m : GeneralRaoFullR X Y n → SelectedAnswers A S → NNReal :=
    G.generalRaoFullPublicFiberMass n σ S
  have hE : FDist.publicFiberEventMassNNReal η m ≠ 0 := by
    exact G.generalRaoFullPublicFiberMass_eventMassNNReal_ne_zero n σ S hS
  have hm : ∀ r a, (m r a : ℝ) ≤ 1 := by
    intro r a
    simpa [m, generalRaoFullPublicFiberMass, η] using
      FDist.publicEventFiberMass_le_one
        (G.generalRaoSource n)
        (generalRaoFullPublicVar (X := X) (Y := Y) S)
        (generalRaoSelectedAliceVar σ S)
        (G.generalRaoSourceWinEvent σ S) r a
  have hprob : pow2 (-d) ≤ FDist.publicFiberEventMass η m := by
    dsimp [η, m]
    rw [G.generalRaoFullPublicFiberMass_eventMass_eq_rawWinsOnProb n σ S]
    exact hdense
  simpa [η, m] using
    avgOutside_publicFiber_kernel_tv_le_of_selectedAnswers
      (α := α) (ρ := GeneralRaoFullR X Y n) (A := A)
      S hout η hE hm K L Kfull Lfull hA hβ hprob hbudget hfiber hK hL

end

end

end Games.Rao
