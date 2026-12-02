import Slice.Agreement.CoordinateNoise
import Mathlib.Algebra.Order.Field.Basic
open Finset

/-!
# Mixed verifier: edge test and endpoint self-consistency

The bounds of `Slice.Agreement.CoordinateNoise` reduce the soundness of the coordinate-noise
tester to two quantitative inputs:

* the edge-test acceptance `edgeConstraintAccept`,
* the endpoint self-agreement `agr1`.

The Unique Games edge test alone cannot force `agr1` to be high, so the verifier must also run
self-consistency tests with constant probability.

This file defines the weighted mixed acceptance `accMixAvg` (a convex combination of these
quantities) and proves the "drop nonnegative terms" inequalities:
`accMixAvg ≥ 1 - ε` forces `acceptAvg` and the endpoint averages of `agr1` to be high.

It then combines these bounds with the per-edge inequality
`edgeConstraintAccept_sub_agreementDefect_le_edgeConstraintSatisfied_pluralityDecodeOracle`
to obtain an explicit lower bound on the weighted value of the plurality-decoded labeling
(`val_pluralityDecodeOracle_ge_of_accMixAvg_ge`).
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators
open scoped BigOperators

noncomputable section

section

variable {n r : Nat}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Label : Type*} [Fintype Label] [DecidableEq Label] [Nonempty Label]
variable {E : Type*} [Fintype E]

/-! ## Simple bounds for `avgOn` of `{0,1}` indicators -/

lemma _root_.Slice.UniqueTester.avgOn_indicator_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (pred : α → Prop)
    [DecidablePred pred] :
    (0 : Real) <= avgOn s (fun x : α => if pred x then (1 : Real) else 0) := by
  classical
  unfold Probability.avgOn
  by_cases hs : s.card = 0
  · simp [hs]
  · have hsum :
        (0 : Real) <= s.sum (fun x : α => if pred x then (1 : Real) else 0) :=
      Finset.sum_nonneg (fun x _hx => by
        by_cases hPx : pred x <;> simp [hPx])
    have hden : (0 : Real) <= (s.card : Real) := by exact Nat.cast_nonneg _
    have : (0 : Real) <=
        (s.sum (fun x : α => if pred x then (1 : Real) else 0)) / (s.card : Real) :=
      div_nonneg hsum hden
    simpa [hs] using this

lemma _root_.Slice.UniqueTester.avgOn_indicator_le_one {α : Type*} [DecidableEq α] (s : Finset α) (pred : α → Prop)
    [DecidablePred pred] :
    avgOn s (fun x : α => if pred x then (1 : Real) else 0) <= 1 := by
  classical
  unfold Probability.avgOn
  by_cases hs : s.card = 0
  · simp [hs]
  · have hpos : (0 : Real) < (s.card : Real) := by
      have : 0 < s.card := Nat.pos_of_ne_zero hs
      exact_mod_cast this
    have hsum :
        s.sum (fun x : α => if pred x then (1 : Real) else 0) <= (s.card : Real) := by
      have hterm : ∀ x ∈ s, (if pred x then (1 : Real) else 0) <= 1 := by
        intro x _hx
        by_cases hPx : pred x <;> simp [hPx]
      have hsum' :
          s.sum (fun x : α => if pred x then (1 : Real) else 0) <= s.sum (fun _x : α => (1 : Real)) :=
        Finset.sum_le_sum (fun x hx => hterm x hx)
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum'
    have : (s.sum (fun x : α => if pred x then (1 : Real) else 0)) / (s.card : Real) <= 1 :=
      (div_le_one hpos).2 hsum
    simpa [hs] using this

/-! ## Basic bounds: `edgeConstraintAccept` and `agr1` lie in `[0,1]` -/

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.coordConstraintAccept_nonneg
    (A : Oracle n r V Label) (c : Games.Unique.Constraint V Label) (i : Fin n) :
    (0 : Real) <= coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i := by
  classical
  unfold coordConstraintAccept
  simpa using
    (avgOn_indicator_nonneg
      (s := (slicesContaining n r i).product (slicesContaining n r i))
      (pred := fun ST : Slice n r × Slice n r => A c.v ST.2 i = c.π (A c.u ST.1 i)))

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.coordConstraintAccept_le_one
    (A : Oracle n r V Label) (c : Games.Unique.Constraint V Label) (i : Fin n) :
    coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i <= 1 := by
  classical
  unfold coordConstraintAccept
  simpa using
    (avgOn_indicator_le_one
      (s := (slicesContaining n r i).product (slicesContaining n r i))
      (pred := fun ST : Slice n r × Slice n r => A c.v ST.2 i = c.π (A c.u ST.1 i)))

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.edgeConstraintAccept_nonneg
    (A : Oracle n r V Label) (c : Games.Unique.Constraint V Label) :
    (0 : Real) <= edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c := by
  classical
  unfold edgeConstraintAccept Probability.avg
  have hsum :
      (0 : Real) <= (Finset.univ.sum fun i : Fin n =>
        coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i) :=
    Finset.sum_nonneg (fun i _hi => coordConstraintAccept_nonneg (n := n) (r := r) (V := V) (Label := Label) A c i)
  have hden : (0 : Real) <= (Fintype.card (Fin n) : Real) := by exact Nat.cast_nonneg _
  exact div_nonneg hsum hden

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.edgeConstraintAccept_le_one
    (A : Oracle n r V Label) (c : Games.Unique.Constraint V Label) :
    edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c <= 1 := by
  classical
  unfold edgeConstraintAccept Probability.avg
  have hsum :
      (Finset.univ.sum fun i : Fin n =>
          coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i)
        <=
      (Finset.univ.sum fun _i : Fin n => (1 : Real)) := by
    refine Finset.sum_le_sum ?_
    intro i _hi
    exact coordConstraintAccept_le_one (n := n) (r := r) (V := V) (Label := Label) A c i
  have hden : (0 : Real) <= (Fintype.card (Fin n) : Real) := by exact Nat.cast_nonneg _
  have hdiv := div_le_div_of_nonneg_right hsum hden
  -- `sum (fun _ => 1) / card` is `card/card`, hence `<= 1`.
  have hcard :
      (Finset.univ.sum fun _i : Fin n => (1 : Real)) / (Fintype.card (Fin n) : Real) <= 1 := by
    by_cases hn : n = 0
    · subst hn
      simp
    · have hne : (Fintype.card (Fin n) : Real) ≠ 0 := by
        simp [Fintype.card_fin, hn]
      have hnReal : (n : Real) ≠ 0 := by exact_mod_cast hn
      simp [Finset.sum_const, nsmul_eq_mul, hnReal]
  exact le_trans (by simpa using hdiv) hcard

omit [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.agr1_nonneg (f : LocalEnsemble n r Label) : (0 : Real) <= agr1 (n := n) (r := r) f := by
  classical
  unfold agr1 Probability.avg
  have hsum :
      (0 : Real) <= Finset.univ.sum (fun i : Fin n => coordAgree (n := n) (r := r) f i) := by
    refine Finset.sum_nonneg ?_
    intro i _hi
    unfold coordAgree
    simpa using
      (avgOn_indicator_nonneg
        (s := (slicesContaining n r i).product (slicesContaining n r i))
        (pred := fun ST : Slice n r × Slice n r => f ST.1 i = f ST.2 i))
  have hden : (0 : Real) <= (Fintype.card (Fin n) : Real) := by exact Nat.cast_nonneg _
  exact div_nonneg hsum hden

omit [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.agr1_le_one (f : LocalEnsemble n r Label) : agr1 (n := n) (r := r) f <= 1 := by
  classical
  unfold agr1 Probability.avg
  have hsum :
      (Finset.univ.sum fun i : Fin n => coordAgree (n := n) (r := r) f i)
        <=
      (Finset.univ.sum fun _i : Fin n => (1 : Real)) := by
    refine Finset.sum_le_sum ?_
    intro i _hi
    unfold coordAgree
    simpa using
      (avgOn_indicator_le_one
        (s := (slicesContaining n r i).product (slicesContaining n r i))
        (pred := fun ST : Slice n r × Slice n r => f ST.1 i = f ST.2 i))
  have hden : (0 : Real) <= (Fintype.card (Fin n) : Real) := by exact Nat.cast_nonneg _
  have hdiv := div_le_div_of_nonneg_right hsum hden
  have hcard :
      (Finset.univ.sum fun _i : Fin n => (1 : Real)) / (Fintype.card (Fin n) : Real) <= 1 := by
    by_cases hn : n = 0
    · subst hn
      simp
    · have hne : (Fintype.card (Fin n) : Real) ≠ 0 := by
        simp [Fintype.card_fin, hn]
      have hnReal : (n : Real) ≠ 0 := by exact_mod_cast hn
      simp [Finset.sum_const, nsmul_eq_mul, hnReal]
  exact le_trans (by simpa using hdiv) hcard

/-! ## Weighted endpoint agreement averages -/

/-- Total `w`-weighted self-agreement `agr1` of the first endpoints `(constr e).u`. -/
def _root_.Slice.UniqueTester.consUWeight
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : Real :=
  Finset.univ.sum (fun e : E => (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u))

/-- Total `w`-weighted self-agreement `agr1` of the second endpoints `(constr e).v`. -/
def _root_.Slice.UniqueTester.consVWeight
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : Real :=
  Finset.univ.sum (fun e : E => (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v))

/-- Weighted average self-agreement of the first endpoints; `0` when the total weight is `0`. -/
noncomputable def _root_.Slice.UniqueTester.consUAvg
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : Real :=
  if _hpos : (0 : Real) < (totalWeight (E := E) w : Real)
  then consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w / (totalWeight (E := E) w : Real)
  else 0

/-- Weighted average self-agreement of the second endpoints; `0` when the total weight is `0`. -/
noncomputable def _root_.Slice.UniqueTester.consVAvg
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : Real :=
  if _hpos : (0 : Real) < (totalWeight (E := E) w : Real)
  then consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w / (totalWeight (E := E) w : Real)
  else 0

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.consUAvg_le_one
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= 1 := by
  classical
  by_cases hpos : (0 : Real) < (totalWeight (E := E) w : Real)
  · have hWnonneg : (0 : Real) <= (totalWeight (E := E) w : Real) := le_of_lt hpos
    have hWne : (totalWeight (E := E) w : Real) ≠ 0 := ne_of_gt hpos
    have hsum :
        consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
          <=
        (totalWeight (E := E) w : Real) := by
      -- termwise: `w*agr1 <= w*1`
      have hterm :
          ∀ e : E,
            (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u)
              <=
            (w e : Real) * (1 : Real) := by
        intro e
        exact mul_le_mul_of_nonneg_left
          (agr1_le_one (n := n) (r := r) (Label := Label) (A (constr e).u))
          (NNReal.coe_nonneg _)
      have hsum' :
          Finset.univ.sum (fun e : E =>
              (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u))
            <=
          Finset.univ.sum (fun e : E => (w e : Real) * (1 : Real)) := by
        exact Finset.sum_le_sum (fun e _he => hterm e)
      simpa [consUWeight, totalWeight, mul_one] using hsum'
    have hdiv := div_le_div_of_nonneg_right hsum hWnonneg
    have hcard : (totalWeight (E := E) w : Real) / (totalWeight (E := E) w : Real) = 1 := by
      simp [hWne]
    simp [consUAvg, hpos]
    exact le_trans (by simpa using hdiv) (by simp [hcard])
  · simp [consUAvg, hpos]

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.consVAvg_le_one
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= 1 := by
  classical
  by_cases hpos : (0 : Real) < (totalWeight (E := E) w : Real)
  · have hWnonneg : (0 : Real) <= (totalWeight (E := E) w : Real) := le_of_lt hpos
    have hWne : (totalWeight (E := E) w : Real) ≠ 0 := ne_of_gt hpos
    have hsum :
        consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
          <=
        (totalWeight (E := E) w : Real) := by
      have hterm :
          ∀ e : E,
            (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v)
              <=
            (w e : Real) * (1 : Real) := by
        intro e
        exact mul_le_mul_of_nonneg_left
          (agr1_le_one (n := n) (r := r) (Label := Label) (A (constr e).v))
          (NNReal.coe_nonneg _)
      have hsum' :
          Finset.univ.sum (fun e : E =>
              (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v))
            <=
          Finset.univ.sum (fun e : E => (w e : Real) * (1 : Real)) := by
        exact Finset.sum_le_sum (fun e _he => hterm e)
      simpa [consVWeight, totalWeight, mul_one] using hsum'
    have hdiv := div_le_div_of_nonneg_right hsum hWnonneg
    have hcard : (totalWeight (E := E) w : Real) / (totalWeight (E := E) w : Real) = 1 := by
      simp [hWne]
    simp [consVAvg, hpos]
    exact le_trans (by simpa using hdiv) (by simp [hcard])
  · simp [consVAvg, hpos]

/-! ## Mixed acceptance -/

/-- Acceptance probability of the mixed verifier: with probability `pEdge` it runs the edge test,
with probabilities `pU` and `pV` the self-agreement test at the first or second endpoint. -/
def _root_.Slice.UniqueTester.accMixAvg
    (pEdge pU pV : Real)
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : Real :=
  pEdge * acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
    +
  pU * consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
    +
  pV * consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w

/-! ## Drop-nonnegative-terms bounds from `accMixAvg >= 1 - eps` -/

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
/-- If the mixed acceptance is at least `1 - ε`, the edge-test acceptance is at least
`1 - ε / pEdge`. -/
lemma _root_.Slice.UniqueTester.edgeAccAvg_ge_one_sub_of_accMixAvg_ge
    {pEdge pU pV eps : Real}
    (hpEdge : 0 < pEdge) (hpU : 0 <= pU) (hpV : 0 <= pV) (hpSum : pEdge + pU + pV = 1)
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hAcc : accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w >= 1 - eps) :
    acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
      >=
    1 - eps / pEdge := by
  classical
  -- `1 - accMix = pEdge*(1-edgeAcc) + ...`
  have hEdgeLeOne :
      acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= 1 := by
    -- weighted average of values in [0,1]
    by_cases hposW : (0 : Real) < (totalWeight (E := E) w : Real)
    · have hWnonneg : (0 : Real) <= (totalWeight (E := E) w : Real) := le_of_lt hposW
      have hWne : (totalWeight (E := E) w : Real) ≠ 0 := ne_of_gt hposW
      have hsum :
          acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            <=
          (totalWeight (E := E) w : Real) := by
        have hterm :
            ∀ e : E,
              (w e : Real) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)
                <=
              (w e : Real) * (1 : Real) := by
          intro e
          exact mul_le_mul_of_nonneg_left
            (edgeConstraintAccept_le_one (n := n) (r := r) (V := V) (Label := Label) A (constr e))
            (NNReal.coe_nonneg _)
        have hsum' :
            Finset.univ.sum (fun e : E =>
                (w e : Real) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e))
              <=
            Finset.univ.sum (fun e : E => (w e : Real) * (1 : Real)) :=
          Finset.sum_le_sum (fun e _he => hterm e)
        simpa [acceptWeight, totalWeight, mul_one] using hsum'
      have hdiv := div_le_div_of_nonneg_right hsum hWnonneg
      have hcard : (totalWeight (E := E) w : Real) / (totalWeight (E := E) w : Real) = 1 := by
        simp [hWne]
      simp [acceptAvg, hposW]
      exact le_trans (by simpa using hdiv) (by simp [hcard])
    · simp [acceptAvg, hposW]
  have hConsULeOne :=
    consUAvg_le_one (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
  have hConsVLeOne :=
    consVAvg_le_one (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
  have hDefU : 0 <= 1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    sub_nonneg.mpr hConsULeOne
  have hDefV : 0 <= 1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    sub_nonneg.mpr hConsVLeOne
  have hDecomp :
      1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w
        =
      pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        +
      pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        +
      pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
    dsimp [accMixAvg]
    -- use `pEdge + pU + pV = 1`
    have : (1 : Real) = pEdge + pU + pV := by simp [hpSum]
    calc
      1 - (pEdge * acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pU * consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pV * consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          =
        (pEdge + pU + pV)
          -
        (pEdge * acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pU * consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pV * consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
            simp [hpSum, sub_eq_add_neg, add_assoc, add_comm]
      _ = _ := by
            ring
  have hDrop :
      pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        <=
      1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := by
    have hU : 0 <= pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) :=
      mul_nonneg hpU hDefU
    have hV : 0 <= pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) :=
      mul_nonneg hpV hDefV
    have :
        pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          <=
        pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          +
        pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          +
        pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
      have h1 :
          pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            <=
          pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            +
          pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
        exact le_add_of_nonneg_right hU
      exact le_trans h1 (le_add_of_nonneg_right hV)
    simpa [hDecomp, add_assoc, add_comm, add_left_comm] using this
  -- turn `accMix >= 1 - eps` into `1 - accMix <= eps`
  have hOneMinus : 1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w <= eps := by
    have htmp : 1 - eps <= accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := hAcc
    have htmp' := add_le_add_right htmp eps
    have h2 :
        1 <= eps + accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using htmp'
    exact (sub_le_iff_le_add).2 h2
  have hMul :
      pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) <= eps :=
    le_trans hDrop hOneMinus
  have hDiv : 1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= eps / pEdge := by
    have hpEdgeNe : pEdge ≠ 0 := ne_of_gt hpEdge
    have hMul' :=
      mul_le_mul_of_nonneg_left hMul (le_of_lt (inv_pos.2 hpEdge))
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hpEdgeNe] using hMul'
  -- convert to `acceptAvg >= 1 - eps/pEdge`
  have h1 : 1 <= eps / pEdge + acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    (sub_le_iff_le_add).1 hDiv
  have h2 : 1 - eps / pEdge <= acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    (sub_le_iff_le_add).2 (by simpa [add_comm, add_left_comm, add_assoc] using h1)
  simpa [ge_iff_le] using h2

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
/-- If the mixed acceptance is at least `1 - ε`, the first-endpoint self-agreement is at least
`1 - ε / pU`. -/
lemma _root_.Slice.UniqueTester.consUAvg_ge_one_sub_of_accMixAvg_ge
    {pEdge pU pV eps : Real}
    (hpU : 0 < pU) (hpEdge : 0 <= pEdge) (hpV : 0 <= pV) (hpSum : pEdge + pU + pV = 1)
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hAcc : accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w >= 1 - eps) :
    consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
      >=
    1 - eps / pU := by
  classical
  have hEdgeLeOne :
      acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= 1 := by
    -- the same weighted-average argument as for `edgeAccAvg_ge_one_sub_of_accMixAvg_ge`
    by_cases hposW : (0 : Real) < (totalWeight (E := E) w : Real)
    · have hWnonneg : (0 : Real) <= (totalWeight (E := E) w : Real) := le_of_lt hposW
      have hWne : (totalWeight (E := E) w : Real) ≠ 0 := ne_of_gt hposW
      have hsum :
          acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            <=
          (totalWeight (E := E) w : Real) := by
        have hterm :
            ∀ e : E,
              (w e : Real) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)
                <=
              (w e : Real) * (1 : Real) := by
          intro e
          exact mul_le_mul_of_nonneg_left
            (edgeConstraintAccept_le_one (n := n) (r := r) (V := V) (Label := Label) A (constr e))
            (NNReal.coe_nonneg _)
        have hsum' :
            Finset.univ.sum (fun e : E =>
                (w e : Real) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e))
              <=
            Finset.univ.sum (fun e : E => (w e : Real) * (1 : Real)) :=
          Finset.sum_le_sum (fun e _he => hterm e)
        simpa [acceptWeight, totalWeight, mul_one] using hsum'
      have hdiv := div_le_div_of_nonneg_right hsum hWnonneg
      have hcard : (totalWeight (E := E) w : Real) / (totalWeight (E := E) w : Real) = 1 := by
        simp [hWne]
      simp [acceptAvg, hposW]
      exact le_trans (by simpa using hdiv) (by simp [hcard])
    · simp [acceptAvg, hposW]
  have hConsULeOne :=
    consUAvg_le_one (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
  have hConsVLeOne :=
    consVAvg_le_one (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
  have hDefEdge : 0 <= 1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    sub_nonneg.mpr hEdgeLeOne
  have hDefV : 0 <= 1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    sub_nonneg.mpr hConsVLeOne
  have hDecomp :
      1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w
        =
      pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        +
      pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        +
      pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
    dsimp [accMixAvg]
    have : (1 : Real) = pEdge + pU + pV := by simp [hpSum]
    calc
      1 - (pEdge * acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pU * consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pV * consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          =
        (pEdge + pU + pV)
          -
        (pEdge * acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pU * consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pV * consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
            simp [hpSum, sub_eq_add_neg, add_assoc, add_comm]
      _ = _ := by ring
  have hDrop :
      pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        <=
      1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := by
    have hEdge : 0 <= pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) :=
      mul_nonneg hpEdge hDefEdge
    have hV : 0 <= pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) :=
      mul_nonneg hpV hDefV
    have :
        pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          <=
        pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          +
        pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          +
        pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
      have h1 :
          pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            <=
          pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            +
          pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
        exact le_add_of_nonneg_left hEdge
      exact le_trans h1 (le_add_of_nonneg_right hV)
    simpa [hDecomp, add_assoc, add_comm, add_left_comm] using this
  have hOneMinus : 1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w <= eps := by
    have htmp : 1 - eps <= accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := hAcc
    have htmp' := add_le_add_right htmp eps
    have : 1 <= eps + accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using htmp'
    exact (sub_le_iff_le_add).2 this
  have hMul :
      pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) <= eps :=
    le_trans hDrop hOneMinus
  have hDiv : 1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= eps / pU := by
    have hpUNe : pU ≠ 0 := ne_of_gt hpU
    have hMul' :=
      mul_le_mul_of_nonneg_left hMul (le_of_lt (inv_pos.2 hpU))
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hpUNe] using hMul'
  have h1 : 1 <= eps / pU + consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    (sub_le_iff_le_add).1 hDiv
  have h2 : 1 - eps / pU <= consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    (sub_le_iff_le_add).2 (by simpa [add_comm, add_left_comm, add_assoc] using h1)
  simpa [ge_iff_le] using h2

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
/-- If the mixed acceptance is at least `1 - ε`, the second-endpoint self-agreement is at least
`1 - ε / pV`. -/
lemma _root_.Slice.UniqueTester.consVAvg_ge_one_sub_of_accMixAvg_ge
    {pEdge pU pV eps : Real}
    (hpV : 0 < pV) (hpEdge : 0 <= pEdge) (hpU : 0 <= pU) (hpSum : pEdge + pU + pV = 1)
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hAcc : accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w >= 1 - eps) :
    consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
      >=
    1 - eps / pV := by
  classical
  have hEdgeLeOne :
      acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= 1 := by
    by_cases hposW : (0 : Real) < (totalWeight (E := E) w : Real)
    · have hWnonneg : (0 : Real) <= (totalWeight (E := E) w : Real) := le_of_lt hposW
      have hWne : (totalWeight (E := E) w : Real) ≠ 0 := ne_of_gt hposW
      have hsum :
          acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            <=
          (totalWeight (E := E) w : Real) := by
        have hterm :
            ∀ e : E,
              (w e : Real) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)
                <=
              (w e : Real) * (1 : Real) := by
          intro e
          exact mul_le_mul_of_nonneg_left
            (edgeConstraintAccept_le_one (n := n) (r := r) (V := V) (Label := Label) A (constr e))
            (NNReal.coe_nonneg _)
        have hsum' :
            Finset.univ.sum (fun e : E =>
                (w e : Real) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e))
              <=
            Finset.univ.sum (fun e : E => (w e : Real) * (1 : Real)) :=
          Finset.sum_le_sum (fun e _he => hterm e)
        simpa [acceptWeight, totalWeight, mul_one] using hsum'
      have hdiv := div_le_div_of_nonneg_right hsum hWnonneg
      have hcard : (totalWeight (E := E) w : Real) / (totalWeight (E := E) w : Real) = 1 := by
        simp [hWne]
      simp [acceptAvg, hposW]
      exact le_trans (by simpa using hdiv) (by simp [hcard])
    · simp [acceptAvg, hposW]
  have hConsULeOne :=
    consUAvg_le_one (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
  have hConsVLeOne :=
    consVAvg_le_one (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
  have hDefEdge : 0 <= 1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    sub_nonneg.mpr hEdgeLeOne
  have hDefU : 0 <= 1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    sub_nonneg.mpr hConsULeOne
  have hDecomp :
      1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w
        =
      pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        +
      pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        +
      pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
    dsimp [accMixAvg]
    calc
      1 - (pEdge * acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pU * consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pV * consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          =
        (pEdge + pU + pV)
          -
        (pEdge * acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pU * consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
            + pV * consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
            simp [hpSum, sub_eq_add_neg, add_assoc, add_comm]
      _ = _ := by ring
  have hDrop :
      pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        <=
      1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := by
    have hEdge : 0 <= pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) :=
      mul_nonneg hpEdge hDefEdge
    have hU : 0 <= pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) :=
      mul_nonneg hpU hDefU
    have :
        pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          <=
        pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          +
        pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          +
        pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
      have h1 :
          pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            <=
          pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            +
          pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
        exact le_add_of_nonneg_left hU
      have h2 :
          pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
              +
            pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            <=
          pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
              +
            (pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
              +
            pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)) := by
        exact le_add_of_nonneg_left hEdge
      have h3 :
          pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
              +
            pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            <=
          pEdge * (1 - acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            +
          pU * (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            +
          pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
        simpa [add_assoc] using h2
      exact le_trans h1 h3
    simpa [hDecomp, add_assoc, add_comm, add_left_comm] using this
  have hOneMinus : 1 - accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w <= eps := by
    have htmp : 1 - eps <= accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := hAcc
    have htmp' := add_le_add_right htmp eps
    have : 1 <= eps + accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using htmp'
    exact (sub_le_iff_le_add).2 this
  have hMul :
      pV * (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) <= eps :=
    le_trans hDrop hOneMinus
  have hDiv : 1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= eps / pV := by
    have hpVNe : pV ≠ 0 := ne_of_gt hpV
    have hMul' :=
      mul_le_mul_of_nonneg_left hMul (le_of_lt (inv_pos.2 hpV))
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hpVNe] using hMul'
  have h1 : 1 <= eps / pV + consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    (sub_le_iff_le_add).1 hDiv
  have h2 : 1 - eps / pV <= consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    (sub_le_iff_le_add).2 (by simpa [add_comm, add_left_comm, add_assoc] using h1)
  simpa [ge_iff_le] using h2

/-! ## Defect term for the per-edge inequality of the plurality decoder -/

/-- Total `w`-weighted agreement defect `(1 - agr1 (A u)) + (1 - agr1 (A v))` over the constraint
list. -/
def _root_.Slice.UniqueTester.defectWeight
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : Real :=
  Finset.univ.sum (fun e : E =>
    (w e : Real) *
      ((1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).u))
        + (1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).v))))

/-- Weighted average agreement defect; `0` when the total weight is `0`. -/
noncomputable def _root_.Slice.UniqueTester.defectAvg
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : Real :=
  if _hpos : (0 : Real) < (totalWeight (E := E) w : Real)
  then defectWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w / (totalWeight (E := E) w : Real)
  else 0

omit [Fintype V] [DecidableEq V] [Fintype Label] [Nonempty Label] in
lemma _root_.Slice.UniqueTester.defectAvg_eq_one_sub_consUAvg_add_one_sub_consVAvg_of_pos
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hpos : (0 : Real) < (totalWeight (E := E) w : Real)) :
    defectAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
      =
    (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
      +
    (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
  classical
  have hWne : (totalWeight (E := E) w : Real) ≠ 0 := ne_of_gt hpos
  unfold defectAvg consUAvg consVAvg
  simp [hpos]
  have hTotal :
      (totalWeight (E := E) w : Real) = ∑ e : E, (w e : Real) := by
    simp [totalWeight]
  have hU :
      Finset.univ.sum (fun e : E => (w e : Real) * (1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).u)))
        =
      (totalWeight (E := E) w : Real) - consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
    unfold consUWeight
    calc
      ∑ e : E, (w e : Real) * (1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).u))
          =
        ∑ e : E, ((w e : Real) - (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u)) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          simp [mul_sub, mul_one]
      _ =
        (∑ e : E, (w e : Real))
          -
        ∑ e : E, (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u) := by
          simp [Finset.sum_sub_distrib]
      _ =
        (totalWeight (E := E) w : Real)
          -
        ∑ e : E, (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).u) := by
          simp [hTotal]
  have hV :
      Finset.univ.sum (fun e : E => (w e : Real) * (1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).v)))
        =
      (totalWeight (E := E) w : Real) - consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
    unfold consVWeight
    calc
      ∑ e : E, (w e : Real) * (1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).v))
          =
        ∑ e : E, ((w e : Real) - (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v)) := by
          refine Finset.sum_congr rfl ?_
          intro e _he
          simp [mul_sub, mul_one]
      _ =
        (∑ e : E, (w e : Real))
          -
        ∑ e : E, (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v) := by
          simp [Finset.sum_sub_distrib]
      _ =
        (totalWeight (E := E) w : Real)
          -
        ∑ e : E, (w e : Real) * agr1 (n := n) (r := r) (Label := Label) (A (constr e).v) := by
          simp [hTotal]
  have hDefW :
      defectWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
        =
      ((totalWeight (E := E) w : Real)
          - consUWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
        +
      ((totalWeight (E := E) w : Real)
          - consVWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w) := by
    unfold defectWeight
    simp [mul_add, Finset.sum_add_distrib, hU, hV]
  simp [hDefW, add_div, div_self hWne, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  simp [neg_div']

/-! ## Averaging the per-edge inequality and concluding a decoded value bound -/
omit [Fintype V] [DecidableEq V] in
/-- For positive total weight, the weighted value of the plurality-decoded labeling is at least
the weighted edge-test acceptance minus the weighted agreement defect. -/
lemma _root_.Slice.UniqueTester.val_pluralityDecodeOracle_ge_acceptAvg_sub_defectAvg
    (hr : 0 < r) (hrn : r <= n)
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : Real) < (totalWeight (E := E) w : Real)) :
    Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E)
        (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) constr w
      >=
    acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
      -
    defectAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
  classical
  have hWnonneg : (0 : Real) <= (totalWeight (E := E) w : Real) := le_of_lt hposW
  -- Pointwise per-edge inequality, multiplied by the weight.
  have hpoint :
      ∀ e : E,
        (w e : Real) *
            (edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)
              -
              ((1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).u))
                + (1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).v))))
          <=
        (w e : Real) *
            edgeConstraintSatisfied (n := n) (V := V) (Label := Label)
              (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) (constr e) := by
    intro e
    have hw : (0 : Real) <= (w e : Real) := NNReal.coe_nonneg _
    have h :=
      edgeConstraintAccept_sub_agreementDefect_le_edgeConstraintSatisfied_pluralityDecodeOracle
        (n := n) (r := r) (V := V) (Label := Label) hr hrn A (constr e)
    exact mul_le_mul_of_nonneg_left h hw
  have hsum :
      Finset.univ.sum (fun e : E =>
          (w e : Real) *
            (edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)
              -
              ((1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).u))
                + (1 - agr1 (n := n) (r := r) (Label := Label) (A (constr e).v)))))
        <=
      Finset.univ.sum (fun e : E =>
          (w e : Real) *
            edgeConstraintSatisfied (n := n) (V := V) (Label := Label)
              (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) (constr e)) := by
    refine Finset.sum_le_sum ?_
    intro e _he
    exact hpoint e
  -- Rewrite the weighted sums into `acceptWeight - defectWeight <= satWeight`.
  have hsum' :
      acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
        -
      defectWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
        <=
      satWeight (n := n) (V := V) (Label := Label) (E := E)
        (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) constr w := by
    simpa [acceptWeight, satWeight, defectWeight, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm]
      using hsum
  have hdiv :=
    div_le_div_of_nonneg_right hsum' hWnonneg
  have hdiv' :
      acceptWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w /
            (totalWeight (E := E) w : Real)
        -
      defectWeight (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w /
            (totalWeight (E := E) w : Real)
        <=
      satWeight (n := n) (V := V) (Label := Label) (E := E)
          (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) constr w /
            (totalWeight (E := E) w : Real) := by
    simpa [sub_div] using hdiv
  simpa [Slice.liftedVal, acceptAvg, defectAvg, hposW, ge_iff_le] using hdiv'

omit [Fintype V] [DecidableEq V] in
/-- Soundness of the mixed verifier: if its acceptance is at least `1 - ε` (with positive test
probabilities summing to `1` and positive total weight), the plurality-decoded labeling has
weighted value at least `1 - ε / pEdge - ε / pU - ε / pV`. -/
theorem _root_.Slice.UniqueTester.val_pluralityDecodeOracle_ge_of_accMixAvg_ge
    {pEdge pU pV eps : Real}
    (hr : 0 < r) (hrn : r <= n)
    (hpEdge : 0 < pEdge) (hpU : 0 < pU) (hpV : 0 < pV) (hpSum : pEdge + pU + pV = 1)
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : Real) < (totalWeight (E := E) w : Real))
    (hAcc : accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV A constr w >= 1 - eps) :
    Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E)
        (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) constr w
      >=
    1 - eps / pEdge - eps / pU - eps / pV := by
  classical
  have hEdgeAcc :=
    edgeAccAvg_ge_one_sub_of_accMixAvg_ge (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (hpEdge := hpEdge) (hpU := le_of_lt hpU) (hpV := le_of_lt hpV) hpSum A constr w hAcc
  have hConsU :=
    consUAvg_ge_one_sub_of_accMixAvg_ge (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (hpU := hpU) (hpEdge := le_of_lt hpEdge) (hpV := le_of_lt hpV) hpSum A constr w hAcc
  have hConsV :=
    consVAvg_ge_one_sub_of_accMixAvg_ge (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (hpV := hpV) (hpEdge := le_of_lt hpEdge) (hpU := le_of_lt hpU) hpSum A constr w hAcc
  have hValBase :=
    val_pluralityDecodeOracle_ge_acceptAvg_sub_defectAvg
      (n := n) (r := r) (V := V) (Label := Label) (E := E) hr hrn A constr w hposW
  have hDefEq :=
    defectAvg_eq_one_sub_consUAvg_add_one_sub_consVAvg_of_pos
      (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w hposW
  -- Upper bound the defect average using the self-agreement lower bounds.
  have hDef :
      defectAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
        <=
      eps / pU + eps / pV := by
    -- Convert `cons* >= 1 - eps/p*` into `1 - cons* <= eps/p*`.
    have hU : 1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= eps / pU := by
      have : 1 <= eps / pU + consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
        have := add_le_add_right hConsU (eps / pU)
        have : 1 <= consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w + eps / pU := by
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        simpa [add_comm, add_left_comm, add_assoc] using this
      exact (sub_le_iff_le_add).2 this
    have hV : 1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w <= eps / pV := by
      have : 1 <= eps / pV + consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w := by
        have := add_le_add_right hConsV (eps / pV)
        have : 1 <= consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w + eps / pV := by
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        simpa [add_comm, add_left_comm, add_assoc] using this
      exact (sub_le_iff_le_add).2 this
    have : (1 - consUAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
            +
          (1 - consVAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w)
          <= eps / pU + eps / pV := add_le_add hU hV
    simpa [hDefEq, add_assoc, add_comm, add_left_comm] using this
  -- Combine: `val >= acceptAvg - defectAvg` and bound `acceptAvg` from below, `defectAvg` from above.
  have hLower :
      (1 - eps / pEdge) - (eps / pU + eps / pV)
        <=
      acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
        -
      defectAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w :=
    sub_le_sub hEdgeAcc hDef
  have hFinalLe :
      (1 - eps / pEdge) - (eps / pU + eps / pV)
        <=
      Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E)
          (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) constr w :=
    le_trans hLower hValBase.le
  have hAlg : (1 - eps / pEdge) - (eps / pU + eps / pV) = 1 - eps / pEdge - eps / pU - eps / pV := by
    ring
  simpa [hAlg, ge_iff_le, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hFinalLe

end
end

end
end Slice
