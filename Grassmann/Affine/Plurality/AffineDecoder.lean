import Grassmann.Affine.Gluing.RestrictionExactification
import Grassmann.Affine.Sampler.Incidence
import Grassmann.Affine.Plurality.PointDecoder

/-!
# Plurality decoding for affine functions on flats

The plurality decoder of `Grassmann.Affine.Plurality.PointDecoder`, applied to the incidence of
points and affine `h`-flats used in the Raz–Safra / Moshkovitz–Raz agreement argument. Each
`h`-flat carries an affine function (a *local affine view*), and `plurality x` is a most common
value at `x` among the views through `x`.

The file proves:

* the average plurality decoding error is at most the probability that two independent views
  through a uniform point disagree there (`avg_affine_plurality_error_le_avg_pair_disagreement`);
* the average over flats of the error against `L x + c` equals the average over points of the
  error over flats through the point (`view_avg_affine_error_eq_pointFiber_avg`);
* if two independent views through a uniform point disagree there with probability at most
  `εPair` and `plurality` differs from an affine function `L x + c` on at most an `εGlobal`
  fraction of points, then all but a `(εPair + εGlobal) / (1 - 1 / |K|)` fraction of the views
  are restrictions of `L x + c`
  (`local_bad_eventProb_le_of_pair_disagreement_and_global_affine_error`).
-/

namespace Grassmann.Affine

open scoped BigOperators

noncomputable section

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h : ℕ}

namespace AffineFunctional

/-- The value at `x` of the local affine function on an `h`-flat through `x`. -/
def pointFiberValue
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (x : V) (Sx : Through (K := K) (V := V) x h) : K :=
  (P Sx.1).evalAt x Sx.2

/-- The event that the local affine function on an `h`-flat through `x` differs from `L x + c`
at `x`. -/
def pointFiberAffineError
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (L : V →ₗ[K] K) (c : K) (x : V)
    (Sx : Through (K := K) (V := V) x h) : Prop :=
  pointFiberValue P x Sx ≠ L x + c

/--
If `plurality x` is a most likely value at `x` of the views through `x`, then the average over
`x` of the probability that a uniform view through `x` differs from `plurality x` is at most the
average probability that two independent uniform views through `x` disagree at `x`.
-/
theorem avg_affine_plurality_error_le_avg_pair_disagreement
    [Fintype V]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    [Fintype K] [DecidableEq K]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (plurality : V → K)
    (hmax :
      ∀ (x : V) (c : K),
        Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberValue P x Sx = c) ≤
          Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberValue P x Sx = plurality x)) :
    Probability.avg
        (fun x : V =>
          Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberValue P x Sx ≠ plurality x)) ≤
      Probability.avg
        (fun x : V =>
          Probability.eventProb
            (fun pair :
                Through (K := K) (V := V) x h × Through (K := K) (V := V) x h =>
              pointFiberValue P x pair.1 ≠ pointFiberValue P x pair.2)) := by
  exact PluralityPointDecoder.avg_plurality_error_le_avg_pair_disagreement
    (Point := V) (Fiber := fun x : V => Through (K := K) (V := V) x h)
    (Color := K)
    (fun x Sx => pointFiberValue P x Sx) plurality hmax

/--
The average over flats `S` of the fraction of points of `S` where `P S` differs from `L x + c`
equals the average over points `x` of the fraction of flats through `x` whose function differs
from `L x + c` at `x`.
-/
theorem view_avg_affine_error_eq_pointFiber_avg
    [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (L : V →ₗ[K] K) (c : K) :
    Probability.avg
        (fun S : CarrierAffFlat K V h =>
          Probability.eventProb (fun x : S.PointSet => (P S).eval x ≠ L x.1 + c)) =
      Probability.avg
        (fun x : V =>
          Probability.eventProb
            (fun Sx : (incidence (K := K) (V := V) h).PointFiber x =>
              (P Sx.1).evalAt x Sx.2 ≠ L x + c)) := by
  let E : (incidence (K := K) (V := V) h).ViewSample → Prop :=
    fun R => (P R.1).evalAt R.2.1 R.2.2 ≠ L R.2.1 + c
  have hinc := viewFirst_avg_eq_pointFirst_avg (K := K) (V := V) (d := h) E
  simp [E, incidence, AffineFunctional.evalAt, PCP.IncidenceSampler.Incidence.viewPointEquiv]
    at hinc ⊢
  exact hinc

/-- The point-averaged affine error of `view_avg_affine_error_eq_pointFiber_avg`, rewritten over
the fibers `Through x h`. -/
theorem pointFiber_avg_affine_error_eq_through_avg
    [Fintype V] [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (L : V →ₗ[K] K) (c : K) :
    Probability.avg
        (fun x : V =>
          Probability.eventProb
            (fun Sx : (incidence (K := K) (V := V) h).PointFiber x =>
              (P Sx.1).evalAt x Sx.2 ≠ L x + c)) =
      Probability.avg
        (fun x : V =>
          Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberAffineError P L c x Sx)) := by
  apply congrArg Probability.avg
  funext x
  exact Probability.eventProb_equiv (pointFiberEquivThrough (K := K) (V := V) (d := h) x)
    (fun Sx : (incidence (K := K) (V := V) h).PointFiber x =>
      (P Sx.1).evalAt x Sx.2 ≠ L x + c)
    (fun Sx : Through (K := K) (V := V) x h =>
      pointFiberAffineError P L c x Sx)
    (by intro Sx; rfl)

/--
Averaging over points `x` the probability of an event `E x` that does not depend on the flat
through `x` gives the probability of `E`.
-/
theorem through_constant_eventProb_avg_eq
    [Fintype V]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (E : V → Prop) :
    Probability.avg
        (fun x : V =>
          Probability.eventProb (fun _Sx : Through (K := K) (V := V) x h => E x)) =
      Probability.eventProb E := by
  classical
  unfold Probability.eventProb
  apply congrArg Probability.avg
  funext x
  by_cases hx : E x
  · simp [hx, Probability.avg]
  · simp [hx, Probability.avg]

/--
Triangle inequality for the point-averaged error: the average fraction of views through `x` that
differ from `L x + c` at `x` is at most the average plurality decoding error plus the fraction of
points where `plurality x ≠ L x + c`.
-/
theorem through_affine_error_avg_le_plurality_error_add_global_error
    [Fintype K] [DecidableEq K] [Fintype V]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (plurality : V → K) (L : V →ₗ[K] K) (c : K) :
    Probability.avg
        (fun x : V =>
          Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberAffineError P L c x Sx)) ≤
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberValue P x Sx ≠ plurality x)) +
        Probability.eventProb (fun x : V => plurality x ≠ L x + c) := by
  classical
  have hpoint :
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberAffineError P L c x Sx)) ≤
        Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberValue P x Sx ≠ plurality x) +
              Probability.eventProb
                (fun _Sx : Through (K := K) (V := V) x h =>
                  plurality x ≠ L x + c)) := by
    exact Probability.avg_le_avg' fun x => by
      have hsubset :
          ∀ Sx : Through (K := K) (V := V) x h,
            pointFiberAffineError P L c x Sx →
              pointFiberValue P x Sx ≠ plurality x ∨ plurality x ≠ L x + c := by
        intro Sx hbad
        by_cases hplurality : pointFiberValue P x Sx = plurality x
        · right
          intro haff
          exact hbad (hplurality.trans haff)
        · left
          exact hplurality
      calc
        Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberAffineError P L c x Sx)
            ≤
          Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberValue P x Sx ≠ plurality x ∨ plurality x ≠ L x + c) :=
            Probability.eventProb_mono hsubset
        _ ≤
          Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberValue P x Sx ≠ plurality x) +
            Probability.eventProb
              (fun _Sx : Through (K := K) (V := V) x h =>
                plurality x ≠ L x + c) :=
            Probability.eventProb_or_le
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberValue P x Sx ≠ plurality x)
              (fun _Sx : Through (K := K) (V := V) x h =>
                plurality x ≠ L x + c)
  have havg_add :
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberValue P x Sx ≠ plurality x) +
              Probability.eventProb
                (fun _Sx : Through (K := K) (V := V) x h =>
                  plurality x ≠ L x + c)) =
        Probability.avg
            (fun x : V =>
              Probability.eventProb
                (fun Sx : Through (K := K) (V := V) x h =>
                  pointFiberValue P x Sx ≠ plurality x)) +
          Probability.avg
            (fun x : V =>
              Probability.eventProb
                (fun _Sx : Through (K := K) (V := V) x h =>
                  plurality x ≠ L x + c)) := by
    unfold Probability.avg
    rw [Finset.sum_add_distrib, add_div]
  have hconst :
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun _Sx : Through (K := K) (V := V) x h =>
                plurality x ≠ L x + c)) =
        Probability.eventProb (fun x : V => plurality x ≠ L x + c) :=
    through_constant_eventProb_avg_eq (K := K) (V := V) (h := h)
      (fun x : V => plurality x ≠ L x + c)
  linarith

/--
If the point-averaged affine error against `L x + c` is at most `ε`, then the fraction of local
views not equal to the restriction of `L x + c` is at most `ε / (1 - 1 / |K|)`.
-/
theorem local_bad_eventProb_le_of_pointFiber_affine_error
    [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (L : V →ₗ[K] K) (c : K) {ε : ℝ}
    (hpoint :
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : (incidence (K := K) (V := V) h).PointFiber x =>
                (P Sx.1).evalAt x Sx.2 ≠ L x + c)) ≤ ε) :
    Probability.eventProb (fun S : CarrierAffFlat K V h => P S ≠ ambientRestriction S L c) ≤
      ε / (1 - 1 / (Fintype.card K : ℝ)) := by
  have hview :
      Probability.avg
          (fun S : CarrierAffFlat K V h =>
            Probability.eventProb (fun x : S.PointSet => (P S).eval x ≠ L x.1 + c)) ≤ ε := by
    rw [view_avg_affine_error_eq_pointFiber_avg P L c]
    exact hpoint
  exact local_bad_eventProb_le_of_average_affine_error P L c hview

/--
`local_bad_eventProb_le_of_pointFiber_affine_error` with the point-averaged error written over the
fibers `Through x h`.
-/
theorem local_bad_eventProb_le_of_through_affine_error
    [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (L : V →ₗ[K] K) (c : K) {ε : ℝ}
    (hpoint :
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberAffineError P L c x Sx)) ≤ ε) :
    Probability.eventProb (fun S : CarrierAffFlat K V h => P S ≠ ambientRestriction S L c) ≤
      ε / (1 - 1 / (Fintype.card K : ℝ)) := by
  exact local_bad_eventProb_le_of_pointFiber_affine_error P L c (by
    rw [pointFiber_avg_affine_error_eq_through_avg]
    exact hpoint)

/--
If the average plurality decoding error is at most `εLocal` and `plurality` differs from
`L x + c` on at most an `εGlobal` fraction of points, then the fraction of local views that are
not the restriction of `L x + c` is at most `(εLocal + εGlobal) / (1 - 1 / |K|)`.
-/
theorem local_bad_eventProb_le_of_plurality_and_global_affine_error
    [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (plurality : V → K) (L : V →ₗ[K] K) (c : K) {εLocal εGlobal : ℝ}
    (hlocal :
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberValue P x Sx ≠ plurality x)) ≤ εLocal)
    (hglobal :
      Probability.eventProb (fun x : V => plurality x ≠ L x + c) ≤ εGlobal) :
    Probability.eventProb (fun S : CarrierAffFlat K V h => P S ≠ ambientRestriction S L c) ≤
      (εLocal + εGlobal) / (1 - 1 / (Fintype.card K : ℝ)) := by
  apply local_bad_eventProb_le_of_through_affine_error P L c
  calc
    Probability.avg
        (fun x : V =>
          Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberAffineError P L c x Sx))
        ≤
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberValue P x Sx ≠ plurality x)) +
        Probability.eventProb (fun x : V => plurality x ≠ L x + c) :=
        through_affine_error_avg_le_plurality_error_add_global_error P plurality L c
    _ ≤ εLocal + εGlobal := by
        linarith

/--
Affine robust agreement after plurality decoding. Let `plurality x` be a most likely value at
`x` of the views through `x`. If two independent uniform views through a uniform point disagree
there with probability at most `εPair`, and `plurality` differs from `L x + c` on at most an
`εGlobal` fraction of points, then all but a `(εPair + εGlobal) / (1 - 1 / |K|)` fraction of the
local affine views are restrictions of `L x + c`.
-/
theorem local_bad_eventProb_le_of_pair_disagreement_and_global_affine_error
    [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Nonempty (CarrierAffFlat K V h)]
    [∀ x : V, Fintype (Through (K := K) (V := V) x h)]
    [∀ x : V, Nonempty (Through (K := K) (V := V) x h)]
    (P : ∀ S : CarrierAffFlat K V h, AffineFunctional S)
    (plurality : V → K) (L : V →ₗ[K] K) (c : K) {εPair εGlobal : ℝ}
    (hmax :
      ∀ (x : V) (a : K),
        Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberValue P x Sx = a) ≤
          Probability.eventProb
            (fun Sx : Through (K := K) (V := V) x h =>
              pointFiberValue P x Sx = plurality x))
    (hpair :
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun pair :
                  Through (K := K) (V := V) x h × Through (K := K) (V := V) x h =>
                pointFiberValue P x pair.1 ≠ pointFiberValue P x pair.2)) ≤ εPair)
    (hglobal :
      Probability.eventProb (fun x : V => plurality x ≠ L x + c) ≤ εGlobal) :
    Probability.eventProb (fun S : CarrierAffFlat K V h => P S ≠ ambientRestriction S L c) ≤
      (εPair + εGlobal) / (1 - 1 / (Fintype.card K : ℝ)) := by
  have hlocal :
      Probability.avg
          (fun x : V =>
            Probability.eventProb
              (fun Sx : Through (K := K) (V := V) x h =>
                pointFiberValue P x Sx ≠ plurality x)) ≤ εPair :=
    (avg_affine_plurality_error_le_avg_pair_disagreement P plurality hmax).trans hpair
  exact local_bad_eventProb_le_of_plurality_and_global_affine_error P plurality L c
    hlocal hglobal

end AffineFunctional

end CarrierAffFlat

end

end Grassmann.Affine
