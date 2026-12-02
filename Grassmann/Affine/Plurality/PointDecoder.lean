import Grassmann.Affine.Plurality.Basic
import Probability.Events.FiniteField
import PCP.Composition.PaperSoundness

/-!
# Pointwise plurality decoder

The finite-probability part of plurality decoding for agreement tests.

The main theorem is `plurality_error_le_pair_disagreement`: if `plurality` is a most likely value
of a function on a finite probability space, then the probability of differing from `plurality`
is at most the probability that two independent samples give different values.
`avg_plurality_error_le_avg_pair_disagreement` averages this over points, each with its own
finite set of local views. `pointPair_disagreement_le_core_disagreement_of_marginal` bounds
point-pair disagreement by core disagreement, given a map from core samples to point-pair samples
along which the disagreement event keeps its probability and whose pullback of that event implies
core disagreement; `avg_plurality_error_le_core_disagreement` combines the two.
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace PluralityPointDecoder

variable {Ω Color Point CoreSample PointPairSample : Type*}

/--
If `plurality` is a most likely value of `value : Ω → Color` on a finite space, then
`P(value ≠ plurality)` is at most the probability that two independent uniform samples give
different values.
-/
theorem plurality_error_le_pair_disagreement
    [Fintype Ω] [Nonempty Ω] [Fintype Color] [DecidableEq Color]
    (value : Ω → Color) (plurality : Color)
    (hmax :
      ∀ c : Color,
        Probability.eventProb (fun ω : Ω => value ω = c) ≤
          Probability.eventProb (fun ω : Ω => value ω = plurality)) :
    Probability.eventProb (fun ω : Ω => value ω ≠ plurality) ≤
      Probability.eventProb (fun pair : Ω × Ω => value pair.1 ≠ value pair.2) := by
  classical
  let mass : ℝ := Probability.eventProb (fun ω : Ω => value ω = plurality)
  have hagree_le :
      Probability.eventProb (fun pair : Ω × Ω => value pair.1 = value pair.2) ≤ mass := by
    unfold mass
    exact Probability.eventProb_prod_le_of_right_fiber_bound
      (fun pair : Ω × Ω => value pair.1 = value pair.2)
      (fun ω => by
        simpa [eq_comm] using hmax (value ω))
  have hsingle_compl :
      Probability.eventProb (fun ω : Ω => value ω ≠ plurality) = 1 - mass := by
    have hnot := Probability.eventProb_not_eq_one_sub
      (fun ω : Ω => value ω = plurality)
    rw [show (fun ω : Ω => value ω ≠ plurality) =
        fun ω : Ω => ¬ value ω = plurality by
      funext ω
      rfl]
    simp [mass, hnot]
  have hpair_compl :
      Probability.eventProb (fun pair : Ω × Ω => value pair.1 ≠ value pair.2) =
        1 - Probability.eventProb (fun pair : Ω × Ω => value pair.1 = value pair.2) := by
    have hnot := Probability.eventProb_not_eq_one_sub
      (fun pair : Ω × Ω => value pair.1 = value pair.2)
    rw [show (fun pair : Ω × Ω => value pair.1 ≠ value pair.2) =
        fun pair : Ω × Ω => ¬ value pair.1 = value pair.2 by
      funext pair
      rfl]
    exact hnot
  rw [hsingle_compl, hpair_compl]
  linarith

/--
Averaged form of `plurality_error_le_pair_disagreement`.

For every point, `Fiber point` is the finite set of local views containing it. If
`plurality point` is a most likely value on that fiber, then the average over points of the
probability that a uniform view differs from `plurality point` is at most the average
probability that two independent uniform views of the fiber differ.
-/
theorem avg_plurality_error_le_avg_pair_disagreement
    {Fiber : Point → Type*} [Fintype Point]
    [∀ point : Point, Fintype (Fiber point)]
    [∀ point : Point, Nonempty (Fiber point)]
    [Fintype Color] [DecidableEq Color]
    (value : ∀ point : Point, Fiber point → Color)
    (plurality : Point → Color)
    (hmax :
      ∀ (point : Point) (c : Color),
        Probability.eventProb (fun view : Fiber point => value point view = c) ≤
          Probability.eventProb (fun view : Fiber point => value point view = plurality point)) :
    Probability.avg
        (fun point : Point =>
          Probability.eventProb (fun view : Fiber point => value point view ≠ plurality point)) ≤
      Probability.avg
        (fun point : Point =>
          Probability.eventProb
            (fun pair : Fiber point × Fiber point =>
              value point pair.1 ≠ value point pair.2)) := by
  exact Probability.avg_le_avg' fun point =>
    plurality_error_le_pair_disagreement
      (value point) (plurality point) (hmax point)

/--
Point-pair disagreement is bounded by core disagreement. Let `coreToPoint` map core samples to
point-pair samples. If the probability of `pointDisag` equals that of its pullback along
`coreToPoint` (`hmarginal`), and the pullback implies `coreDisag`, then
`P(pointDisag) ≤ P(coreDisag)`.
-/
theorem pointPair_disagreement_le_core_disagreement_of_marginal
    [Fintype CoreSample] [Fintype PointPairSample]
    (coreToPoint : CoreSample → PointPairSample)
    (coreDisag : CoreSample → Prop) (pointDisag : PointPairSample → Prop)
    (hmarginal :
      Probability.eventProb pointDisag =
        Probability.eventProb (fun core : CoreSample => pointDisag (coreToPoint core)))
    (hsubset :
      ∀ core : CoreSample, pointDisag (coreToPoint core) → coreDisag core) :
    Probability.eventProb pointDisag ≤ Probability.eventProb coreDisag := by
  rw [hmarginal]
  exact Probability.eventProb_mono hsubset

/--
Plurality decoding error bounded by core disagreement: if `plurality` is a most likely value on
every fiber, the fiber-averaged pair disagreement equals the disagreement probability on the
point-pair sample space (`hpointPairAvg`), the point-pair disagreement probability equals that of
its pullback to core samples (`hmarginal`), the pullback implies `coreDisag`, and
`P(coreDisag) ≤ ε`, then the average plurality decoding error is at most `ε`.
-/
theorem avg_plurality_error_le_core_disagreement
    {Fiber : Point → Type*} [Fintype Point]
    [∀ point : Point, Fintype (Fiber point)]
    [∀ point : Point, Nonempty (Fiber point)]
    [Fintype Color] [DecidableEq Color]
    [Fintype CoreSample] [Fintype PointPairSample]
    (value : ∀ point : Point, Fiber point → Color)
    (plurality : Point → Color)
    (pointPairValue : PointPairSample → Color × Color)
    (coreToPoint : CoreSample → PointPairSample)
    (coreDisag : CoreSample → Prop) {ε : ℝ}
    (hmax :
      ∀ (point : Point) (c : Color),
        Probability.eventProb (fun view : Fiber point => value point view = c) ≤
          Probability.eventProb (fun view : Fiber point => value point view = plurality point))
    (hpointPairAvg :
      Probability.avg
          (fun point : Point =>
            Probability.eventProb
              (fun pair : Fiber point × Fiber point =>
                value point pair.1 ≠ value point pair.2)) =
        Probability.eventProb
          (fun sample : PointPairSample => (pointPairValue sample).1 ≠ (pointPairValue sample).2))
    (hmarginal :
      Probability.eventProb
          (fun sample : PointPairSample => (pointPairValue sample).1 ≠ (pointPairValue sample).2) =
        Probability.eventProb
          (fun core : CoreSample =>
            (pointPairValue (coreToPoint core)).1 ≠ (pointPairValue (coreToPoint core)).2))
    (hsubset :
      ∀ core : CoreSample,
        (pointPairValue (coreToPoint core)).1 ≠ (pointPairValue (coreToPoint core)).2 →
          coreDisag core)
    (hcore : Probability.eventProb coreDisag ≤ ε) :
    Probability.avg
        (fun point : Point =>
          Probability.eventProb (fun view : Fiber point => value point view ≠ plurality point)) ≤ ε := by
  calc
    Probability.avg
        (fun point : Point =>
          Probability.eventProb (fun view : Fiber point => value point view ≠ plurality point))
        ≤ Probability.avg
            (fun point : Point =>
              Probability.eventProb
                (fun pair : Fiber point × Fiber point =>
                  value point pair.1 ≠ value point pair.2)) :=
          avg_plurality_error_le_avg_pair_disagreement value plurality hmax
    _ =
        Probability.eventProb
          (fun sample : PointPairSample => (pointPairValue sample).1 ≠ (pointPairValue sample).2) :=
          hpointPairAvg
    _ ≤ Probability.eventProb coreDisag :=
          pointPair_disagreement_le_core_disagreement_of_marginal
            coreToPoint coreDisag
            (fun sample : PointPairSample => (pointPairValue sample).1 ≠ (pointPairValue sample).2)
            hmarginal hsubset
    _ ≤ ε := hcore

end PluralityPointDecoder

end

end Grassmann.Affine
