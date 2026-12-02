import PCP.EncodedLabelCover.Succinct.Verifier
import Probability.Events.Basic
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction

/-!
# The gap promise problem for succinct projection games

Instances are canonically encoded succinct two-query games (`PCP.Succinct.Instance`): a query
table and a local acceptance circuit evaluated on each random string. `frontierGapPromise ε` has as YES
instances the projection games that are perfectly satisfiable, and as NO instances the valid
projection games in which every global labeling satisfies at most an `ε` fraction of the random
strings. The two sides are disjoint for `ε < 1` (`Instance.not_satisfiable_of_valueAtMost`), and
`frontierGapPromise_mem_PromiseNP` shows the promise problem is in promise-NP, with the satisfiability
language `yesLanguage` as the NP language. The projection property is part of the promise, so
the NP verifier does not check it.
-/

namespace PCP.Succinct
open UniqueGames.DKKMS

/-- The game is a projection game: on every random string `i < 2^coinLength` and for every left
answer `a`, the local circuit accepts at most one right answer `b`. The condition quantifies over
all answers, not over the answers of one global labeling. -/
def Instance.IsProjection (I : Instance) : Prop :=
  ∀ i < 2^I.coinLength, ∀ (a : Fin I.leftWidth → Bool) (b c : Fin I.rightWidth → Bool),
    circuitFamilyAccept (I.circuit,
      wirePair I.publicInput (wirePair (tapeBits I.coinLength i) (wirePair (List.ofFn a) (List.ofFn b)))) = true →
    circuitFamilyAccept (I.circuit,
      wirePair I.publicInput (wirePair (tapeBits I.coinLength i) (wirePair (List.ofFn a) (List.ofFn c)))) = true →
    b=c

/-- Soundness at level `ε`: if the instance is valid, every global labeling makes the local
circuit accept on at most an `ε` fraction of the `2^coinLength` random strings. -/
def Instance.ValueAtMost (I : Instance) (ε : ℝ) : Prop :=
  ∀ h : I.Valid, ∀ labels : I.Labeling,
    Probability.eventProb (fun i : Fin (2^I.coinLength) =>
      circuitFamilyAccept (I.circuit, I.labelInput h labels i.val) = true) ≤ ε

/-- An instance of value at most `ε < 1` is not satisfiable. -/
theorem Instance.not_satisfiable_of_valueAtMost (I : Instance) {ε : ℝ}
    (hε : ε<1) (hno : I.ValueAtMost ε) : ¬ I.Satisfiable := by
  rintro ⟨hvalid,labels,hall⟩
  have hevent : (fun i : Fin (2^I.coinLength) =>
      circuitFamilyAccept (I.circuit, I.labelInput hvalid labels i.val) = true) =
      (fun _ => True) := by
    funext i
    exact propext ⟨fun _ => True.intro,
      fun _ => hall i.val i.isLt⟩
  have hbound := hno hvalid labels
  rw [hevent,Probability.eventProb_const] at hbound
  norm_num [Probability.propIndicator] at hbound
  exact (not_le_of_gt hε) hbound

/-- The gap promise problem for succinct projection games at soundness `ε < 1`. YES: canonical
encodings of satisfiable projection games. NO: canonical encodings of valid projection games of
value at most `ε`. -/
def frontierGapPromise (ε : ℝ) (hε : ε<1) : Cslib.Complexity.PromiseProblem (List Bool) where
  yes := {bits | canonicalize bits=bits ∧ (decode bits).IsProjection ∧ (decode bits).Satisfiable}
  no := {bits | canonicalize bits=bits ∧ (decode bits).Valid ∧
    (decode bits).IsProjection ∧ (decode bits).ValueAtMost ε}
  disjoint := by
    apply Set.disjoint_left.mpr
    intro bits hyes hno
    exact (decode bits).not_satisfiable_of_valueAtMost hε hno.2.2.2 hyes.2.2

theorem frontierGapPromise_mem_PromiseNP (ε : ℝ) (hε : ε < 1) :
    frontierGapPromise ε hε ∈ Cslib.Complexity.PromiseNP Turing.MultiTapeTM.encBits := by
  refine ⟨yesLanguage, yesLanguage_mem_frontierNP, ?_, Set.disjoint_left.mpr ?_⟩
  · intro bits hyes
    exact ⟨hyes.1, hyes.2.2⟩
  · intro bits hyes hno
    exact (decode bits).not_satisfiable_of_valueAtMost hε hno.2.2.2 hyes.2

end PCP.Succinct
