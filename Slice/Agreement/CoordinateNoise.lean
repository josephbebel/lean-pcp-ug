import Slice.Agreement.Plurality
import Games.Unique.ConstraintList
import Slice.Agreement.UniqueGame
open Finset

/-!
# Coordinate-noise Unique Games tester (constant-noise sampler)

A coordinate-noise tester, written in finite-average style:

* pick a coordinate `i : Fin n` uniformly,
* sample `S,T : Slice n r` independently from the uniform distribution on `r`-subsets containing `i`,
* query two (possibly different) vertex-oracles at coordinate `i`,
* check a Unique Games constraint `π` between their answers.

It proves the union-bound inequality

`accept ≤ satisfied + endpointErrors`,

and its weighted form “value ≥ accept - error”.

The sampler is the complete-graph kernel on the conditional slice `Ω_i`, which has constant
spectral gap; no `T_ρ` Markov kernel on the slice is used.
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real
open scoped BigOperators

noncomputable section

section

variable {n r : ℕ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Label : Type*} [DecidableEq Label]

/-- An oracle for the tester: each vertex `v` carries a local ensemble on the slice, i.e. a
labeling `A v S : Fin n → Label` for every `r`-subset `S`. -/
abbrev _root_.Slice.UniqueTester.Oracle (n r : ℕ) (V Label : Type*) : Type _ :=
  V → LocalEnsemble n r Label

/-! ## Coordinate-conditioned constraint acceptance -/

/-- Acceptance probability of the test on constraint `c` at coordinate `i`: the probability,
over independent uniform `S, T` among the `r`-subsets containing `i`, that
`A c.v T i = c.π (A c.u S i)`. -/
def _root_.Slice.UniqueTester.coordConstraintAccept
    (A : Oracle n r V Label) (c : Games.Unique.Constraint V Label) (i : Fin n) : ℝ :=
  avgOn ((slicesContaining n r i).product (slicesContaining n r i))
    (fun ST : Slice n r × Slice n r =>
      if A c.v ST.2 i = c.π (A c.u ST.1 i) then (1 : ℝ) else 0)

/-- Acceptance probability of the test on constraint `c`, averaged over a uniform coordinate
`i : Fin n`. -/
def _root_.Slice.UniqueTester.edgeConstraintAccept
    (A : Oracle n r V Label) (c : Games.Unique.Constraint V Label) : ℝ :=
  avg (fun i : Fin n => coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i)

/-- The global labeling `g` satisfies the constraint `c` at coordinate `i`:
`c.π (g c.u i) = g c.v i`. -/
def _root_.Slice.UniqueTester.coordConstraintSatisfied
    (g : V → Fin n → Label) (c : Games.Unique.Constraint V Label) (i : Fin n) : Prop :=
  c.π (g c.u i) = g c.v i

instance _root_.Slice.UniqueTester.coordConstraintSatisfied_decidable
    (g : V → Fin n → Label) (c : Games.Unique.Constraint V Label) (i : Fin n) :
    Decidable (coordConstraintSatisfied (n := n) (V := V) (Label := Label) g c i) :=
  inferInstanceAs (Decidable (c.π (g c.u i) = g c.v i))

/-- The `0/1` indicator of `coordConstraintSatisfied g c i`. -/
def _root_.Slice.UniqueTester.coordConstraintSatisfiedInd
    (g : V → Fin n → Label) (c : Games.Unique.Constraint V Label) (i : Fin n) : ℝ :=
  if coordConstraintSatisfied (n := n) (V := V) (Label := Label) g c i then (1 : ℝ) else 0

/-- The fraction of coordinates `i : Fin n` at which `g` satisfies the constraint `c`. -/
def _root_.Slice.UniqueTester.edgeConstraintSatisfied
    (g : V → Fin n → Label) (c : Games.Unique.Constraint V Label) : ℝ :=
  avg (fun i : Fin n => coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i)

/-! ## Endpoint decoding error terms -/

/-- Decoding error of vertex `v` at coordinate `i`: the probability, over a uniform `r`-subset
`S ∋ i`, that the oracle's answer `A v S i` differs from the proposed label `g v i`. -/
def _root_.Slice.UniqueTester.vertexCoordError
    (A : Oracle n r V Label) (g : V → Fin n → Label) (v : V) (i : Fin n) : ℝ :=
  coordError (n := n) (r := r) (Label := Label) (A v) (g v) i

/-- Decoding error of a constraint at coordinate `i`: the sum of the errors of its two
endpoints. -/
def _root_.Slice.UniqueTester.edgeCoordError
    (A : Oracle n r V Label) (g : V → Fin n → Label) (c : Games.Unique.Constraint V Label) (i : Fin n) : ℝ :=
  vertexCoordError (n := n) (r := r) (V := V) (Label := Label) A g c.u i
    +
  vertexCoordError (n := n) (r := r) (V := V) (Label := Label) A g c.v i

/-- Decoding error of a constraint, averaged over a uniform coordinate `i : Fin n`. -/
def _root_.Slice.UniqueTester.edgeError
    (A : Oracle n r V Label) (g : V → Fin n → Label) (c : Games.Unique.Constraint V Label) : ℝ :=
  avg (fun i : Fin n => edgeCoordError (n := n) (r := r) (V := V) (Label := Label) A g c i)

/-! ## Union bound: accept ≤ satisfied + errors -/
omit [Fintype V] [DecidableEq V] in
/-- Union bound at one coordinate: the acceptance probability on `c` at `i` is at most the
satisfaction indicator of `g` plus the decoding errors of the two endpoints. -/
lemma _root_.Slice.UniqueTester.coordConstraintAccept_le_satisfiedInd_add_edgeCoordError
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Oracle n r V Label) (g : V → Fin n → Label)
    (c : Games.Unique.Constraint V Label) (i : Fin n) :
    coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i
      ≤
    coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i
      +
    edgeCoordError (n := n) (r := r) (V := V) (Label := Label) A g c i := by
  classical
  let s : Finset (Slice n r) := slicesContaining n r i
  let sp : Finset (Slice n r × Slice n r) := s.product s
  have hs : s.card ≠ 0 := slicesContaining_card_ne_zero (n := n) (r := r) hr hrn i
  have hsp : sp.card ≠ 0 := by
    simpa [sp, Finset.card_product] using Nat.mul_ne_zero hs hs

  -- Pointwise inequality on the product: accept forces satisfaction unless an endpoint mismatches `g`.
  have hpoint :
      ∀ p ∈ sp,
        (if A c.v p.2 i = c.π (A c.u p.1 i) then (1 : ℝ) else 0)
          ≤
        (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
          +
        ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
          + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i) := by
    intro p _hp
    by_cases hacc : A c.v p.2 i = c.π (A c.u p.1 i)
    · -- accept case
      by_cases hsat : coordConstraintSatisfied (n := n) (V := V) (Label := Label) g c i
      · -- satisfied ⇒ satisfiedInd = 1, so RHS ≥ 1
        have : (1 : ℝ) ≤
            (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
              + ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1) + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i) := by
          by_cases hu : A c.u p.1 i = g c.u i <;>
            by_cases hv : A c.v p.2 i = g c.v i <;>
            simp [coordConstraintSatisfiedInd, hsat, hu, hv]
        simpa [hacc] using this
      · -- not satisfied: if both endpoints match `g`, acceptance implies satisfaction (contradiction).
        by_cases hu : A c.u p.1 i = g c.u i
        · by_cases hv : A c.v p.2 i = g c.v i
          · have hsat' : coordConstraintSatisfied (n := n) (V := V) (Label := Label) g c i := by
              dsimp [coordConstraintSatisfied]
              have : g c.v i = c.π (g c.u i) := by
                simpa [hu, hv] using hacc
              simpa [eq_comm] using this.symm
            exact (hsat hsat').elim
          · -- `hv` is false, so the RHS has a `+ 1` from the `v`-error.
            have : (1 : ℝ) ≤
                (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
                  + ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
                    + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i) := by
              simp [coordConstraintSatisfiedInd, hsat, hu, hv, add_comm]
            simpa [hacc] using this
        · -- `hu` is false, so the RHS has a `+ 1` from the `u`-error.
          have : (1 : ℝ) ≤
              (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
                + ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
                  + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i) := by
            by_cases hv : A c.v p.2 i = g c.v i <;>
              simp [coordConstraintSatisfiedInd, hsat, hu, hv, add_comm]
          simpa [hacc] using this
    · -- reject case: LHS is 0 and RHS is nonnegative
      have hnonneg :
          0 ≤ (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
                + ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
                  + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i) := by
        have h0 : 0 ≤ coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i := by
          by_cases hsat : coordConstraintSatisfied (n := n) (V := V) (Label := Label) g c i <;>
            simp [coordConstraintSatisfiedInd, hsat]
        have h1 : 0 ≤ (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1) := by
          by_cases h : A c.u p.1 i = g c.u i <;> simp [h]
        have h2 : 0 ≤ (if A c.v p.2 i = g c.v i then (0 : ℝ) else 1) := by
          by_cases h : A c.v p.2 i = g c.v i <;> simp [h]
        linarith
      simpa [hacc] using hnonneg

  -- Average the pointwise inequality over the product, and project to `coordError`.
  have hsum :
      sp.sum (fun p : Slice n r × Slice n r =>
        if A c.v p.2 i = c.π (A c.u p.1 i) then (1 : ℝ) else 0)
        ≤
      sp.sum (fun p : Slice n r × Slice n r =>
        (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
          +
        ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
          + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i)) := by
    refine Finset.sum_le_sum ?_
    intro p hp
    exact hpoint p hp

  have hdiv :
      avgOn sp (fun p : Slice n r × Slice n r =>
          if A c.v p.2 i = c.π (A c.u p.1 i) then (1 : ℝ) else 0)
        ≤
      avgOn sp (fun p : Slice n r × Slice n r =>
          (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
            +
          ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
            + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i)) := by
    have hsp_nonneg : 0 ≤ (sp.card : ℝ) := by exact Nat.cast_nonneg _
    have hdiv' :
        sp.sum (fun p : Slice n r × Slice n r =>
          if A c.v p.2 i = c.π (A c.u p.1 i) then (1 : ℝ) else 0) / (sp.card : ℝ)
          ≤
        sp.sum (fun p : Slice n r × Slice n r =>
          (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
            +
          ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
            + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i)) / (sp.card : ℝ) :=
      div_le_div_of_nonneg_right hsum hsp_nonneg
    simpa [Probability.avgOn, hsp] using hdiv'

  have haccept :
      coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i
        =
      avgOn sp (fun p : Slice n r × Slice n r =>
        if A c.v p.2 i = c.π (A c.u p.1 i) then (1 : ℝ) else 0) := by
    simp [coordConstraintAccept, sp, s]

  have hsatConst :
      avgOn sp (fun _p : Slice n r × Slice n r =>
        coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i)
        =
      coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i := by
    simpa [sp] using
      avgOn_const (α := Slice n r × Slice n r) (s := sp) hsp
        (coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i)

  have hleft :
      avgOn sp (fun p : Slice n r × Slice n r =>
        if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
        =
      vertexCoordError (n := n) (r := r) (V := V) (Label := Label) A g c.u i := by
    -- Project `avgOn` over the product to the left coordinate.
    simpa [vertexCoordError, coordError, sp, s] using
      avgOn_product_left (α := Slice n r) (β := Slice n r)
        (s := s) (t := s) hs hs (fun S : Slice n r => if A c.u S i = g c.u i then (0 : ℝ) else 1)

  have hright :
      avgOn sp (fun p : Slice n r × Slice n r =>
        if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
        =
      vertexCoordError (n := n) (r := r) (V := V) (Label := Label) A g c.v i := by
    -- Project `avgOn` over the product to the right coordinate.
    simpa [vertexCoordError, coordError, sp, s] using
      avgOn_product_right (α := Slice n r) (β := Slice n r)
        (s := s) (t := s) hs hs (fun T : Slice n r => if A c.v T i = g c.v i then (0 : ℝ) else 1)

  -- Split the RHS average into a constant plus two projected errors.
  have hR :
      avgOn sp (fun p : Slice n r × Slice n r =>
          (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
            +
          ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
            + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i))
        =
      coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i
        +
      vertexCoordError (n := n) (r := r) (V := V) (Label := Label) A g c.u i
        +
      vertexCoordError (n := n) (r := r) (V := V) (Label := Label) A g c.v i := by
    have havg :
        avgOn sp (fun p : Slice n r × Slice n r =>
            (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
              +
            ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
                + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i))
          =
        avgOn sp (fun p : Slice n r × Slice n r =>
            if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
          +
        avgOn sp (fun p : Slice n r × Slice n r =>
            if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
          +
        avgOn sp (fun _p : Slice n r × Slice n r =>
            coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i) := by
      simp [Probability.avgOn, hsp, Finset.sum_add_distrib, add_comm, add_left_comm, add_div]
    simp [havg, hsatConst, hleft, hright, add_assoc, add_comm]

  have hacc_le :
      coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i
        ≤
      avgOn sp (fun p : Slice n r × Slice n r =>
          (if A c.u p.1 i = g c.u i then (0 : ℝ) else 1)
            +
          ((if A c.v p.2 i = g c.v i then (0 : ℝ) else 1)
            + coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i)) := by
    simpa [haccept] using hdiv
  have := le_trans hacc_le (le_of_eq hR)
  simpa [edgeCoordError, vertexCoordError, add_assoc, add_comm, add_left_comm] using this

omit [Fintype V] [DecidableEq V] in
/-- Union bound for one constraint: acceptance is at most the fraction of coordinates at which `g`
satisfies `c`, plus the endpoint decoding error. -/
lemma _root_.Slice.UniqueTester.edgeConstraintAccept_le_edgeConstraintSatisfied_add_edgeError
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Oracle n r V Label) (g : V → Fin n → Label)
    (c : Games.Unique.Constraint V Label) :
    edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c
      ≤
    edgeConstraintSatisfied (n := n) (V := V) (Label := Label) g c
      +
    edgeError (n := n) (r := r) (V := V) (Label := Label) A g c := by
  classical
  -- Average the coordinate-level inequality over `i : Fin n`.
  have hpoint :
      ∀ i : Fin n,
        coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i
          ≤
        coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i
          +
        edgeCoordError (n := n) (r := r) (V := V) (Label := Label) A g c i := by
    intro i
    simpa using
      coordConstraintAccept_le_satisfiedInd_add_edgeCoordError
        (n := n) (r := r) (V := V) (Label := Label) hr hrn A g c i
  unfold edgeConstraintAccept edgeConstraintSatisfied edgeError Probability.avg
  have hsum :
      (Finset.univ.sum fun i : Fin n =>
          coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i)
        ≤
      (Finset.univ.sum fun i : Fin n =>
          coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i
            + edgeCoordError (n := n) (r := r) (V := V) (Label := Label) A g c i) := by
    refine Finset.sum_le_sum ?_
    intro i _hi
    exact hpoint i
  have hcard_nonneg : 0 ≤ (Fintype.card (Fin n) : ℝ) := by exact Nat.cast_nonneg _
  have hdiv :
      (Finset.univ.sum fun i : Fin n =>
          coordConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c i) / (Fintype.card (Fin n) : ℝ)
        ≤
      (Finset.univ.sum fun i : Fin n =>
          coordConstraintSatisfiedInd (n := n) (V := V) (Label := Label) g c i
            + edgeCoordError (n := n) (r := r) (V := V) (Label := Label) A g c i) / (Fintype.card (Fin n) : ℝ) :=
    div_le_div_of_nonneg_right hsum hcard_nonneg
  simpa [Finset.sum_add_distrib, add_div] using hdiv

/-! ## Weighted form: value ≥ accept - error -/

section Weighted

variable {E : Type*} [Fintype E]

/-- Total `w`-weighted acceptance probability over the constraint list `constr`. -/
def _root_.Slice.UniqueTester.acceptWeight
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : ℝ :=
  ∑ e : E, (w e : ℝ) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)

/-- Total `w`-weighted satisfaction of the labeling `g` over the constraint list `constr`. -/
def _root_.Slice.UniqueTester.satWeight
    (g : V → Fin n → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : ℝ :=
  ∑ e : E, (w e : ℝ) * edgeConstraintSatisfied (n := n) (V := V) (Label := Label) g (constr e)

/-- Total `w`-weighted decoding error over the constraint list `constr`. -/
def _root_.Slice.UniqueTester.errorWeight
    (A : Oracle n r V Label) (g : V → Fin n → Label)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : ℝ :=
  ∑ e : E, (w e : ℝ) * edgeError (n := n) (r := r) (V := V) (Label := Label) A g (constr e)

/-- Total weight `∑ e, w e` of the constraint list. -/
def _root_.Slice.UniqueTester.totalWeight (w : E → NNReal) : NNReal :=
  ∑ e : E, w e

/-- Weighted average acceptance probability; defined as `0` when the total weight is `0`. -/
noncomputable def _root_.Slice.UniqueTester.acceptAvg
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : ℝ :=
  if _hpos : (0 : ℝ) < (totalWeight (E := E) w : ℝ)
  then acceptWeight (n := n) (r := r) (V := V) (Label := Label) A constr w / (totalWeight (E := E) w : ℝ)
  else 0

/-- Weighted average decoding error; defined as `0` when the total weight is `0`. -/
noncomputable def _root_.Slice.UniqueTester.errorAvg
    (A : Oracle n r V Label) (g : V → Fin n → Label)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : ℝ :=
  if _hpos : (0 : ℝ) < (totalWeight (E := E) w : ℝ)
  then errorWeight (n := n) (r := r) (V := V) (Label := Label) A g constr w / (totalWeight (E := E) w : ℝ)
  else 0

/-- Weighted average satisfaction of the labeling `g`, i.e. the value of the coordinate-lifted
Unique Games instance under `g`; defined as `0` when the total weight is `0`. -/
noncomputable def _root_.Slice.liftedVal
    (g : V → Fin n → Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) : ℝ :=
  if _hpos : (0 : ℝ) < (totalWeight (E := E) w : ℝ)
  then satWeight (n := n) (V := V) (Label := Label) g constr w / (totalWeight (E := E) w : ℝ)
  else 0

omit [Fintype V] [DecidableEq V] in
/-- Weighted union bound: the value of the decoded labeling `g` is at least the weighted
acceptance probability minus the weighted decoding error. -/
theorem _root_.Slice.UniqueTester.val_ge_acceptAvg_sub_errorAvg
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Oracle n r V Label) (g : V → Fin n → Label)
    (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal) :
    Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E) g constr w
      ≥
    acceptAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A constr w
      -
    errorAvg (n := n) (r := r) (V := V) (Label := Label) (E := E) A g constr w := by
  classical
  by_cases hpos : (0 : ℝ) < (totalWeight (E := E) w : ℝ)
  · have hpoint :
        ∀ e : E,
          (w e : ℝ) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)
            ≤
          (w e : ℝ) * edgeConstraintSatisfied (n := n) (V := V) (Label := Label) g (constr e)
            +
          (w e : ℝ) * edgeError (n := n) (r := r) (V := V) (Label := Label) A g (constr e) := by
      intro e
      have hw : 0 ≤ (w e : ℝ) := by exact NNReal.coe_nonneg _
      have h :=
        edgeConstraintAccept_le_edgeConstraintSatisfied_add_edgeError
          (n := n) (r := r) (V := V) (Label := Label) hr hrn A g (constr e)
      have hmul : (w e : ℝ) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e)
          ≤ (w e : ℝ) * (edgeConstraintSatisfied (n := n) (V := V) (Label := Label) g (constr e)
            + edgeError (n := n) (r := r) (V := V) (Label := Label) A g (constr e)) :=
        mul_le_mul_of_nonneg_left h hw
      simpa [mul_add, add_assoc, add_comm, add_left_comm] using hmul
    have hsum :
        acceptWeight (n := n) (r := r) (V := V) (Label := Label) A constr w
          ≤
        satWeight (n := n) (V := V) (Label := Label) g constr w
          +
        errorWeight (n := n) (r := r) (V := V) (Label := Label) A g constr w := by
      unfold acceptWeight satWeight errorWeight
      have hsum' :
          (Finset.univ.sum fun e : E =>
              (w e : ℝ) * edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A (constr e))
            ≤
          (Finset.univ.sum fun e : E =>
              (w e : ℝ) * edgeConstraintSatisfied (n := n) (V := V) (Label := Label) g (constr e)
                +
              (w e : ℝ) * edgeError (n := n) (r := r) (V := V) (Label := Label) A g (constr e)) := by
        refine Finset.sum_le_sum ?_
        intro e _he
        simpa using hpoint e
      simpa [Finset.sum_add_distrib, add_assoc, add_comm, add_left_comm] using hsum'
    have htpos : 0 < (totalWeight (E := E) w : ℝ) := hpos
    have htnonneg : 0 ≤ (totalWeight (E := E) w : ℝ) := le_of_lt htpos
    have hdiv :
        acceptWeight (n := n) (r := r) (V := V) (Label := Label) A constr w / (totalWeight (E := E) w : ℝ)
          ≤
        (satWeight (n := n) (V := V) (Label := Label) g constr w
          + errorWeight (n := n) (r := r) (V := V) (Label := Label) A g constr w) / (totalWeight (E := E) w : ℝ) :=
      div_le_div_of_nonneg_right hsum htnonneg
    have hfrac :
        acceptWeight (n := n) (r := r) (V := V) (Label := Label) A constr w / (totalWeight (E := E) w : ℝ)
          ≤
        satWeight (n := n) (V := V) (Label := Label) g constr w / (totalWeight (E := E) w : ℝ)
          +
        errorWeight (n := n) (r := r) (V := V) (Label := Label) A g constr w / (totalWeight (E := E) w : ℝ) := by
      simpa [add_div] using hdiv
    have hmain :
        satWeight (n := n) (V := V) (Label := Label) g constr w / (totalWeight (E := E) w : ℝ)
          ≥
        acceptWeight (n := n) (r := r) (V := V) (Label := Label) A constr w / (totalWeight (E := E) w : ℝ)
          -
        errorWeight (n := n) (r := r) (V := V) (Label := Label) A g constr w / (totalWeight (E := E) w : ℝ) :=
      (sub_le_iff_le_add).2 hfrac
    simpa [Slice.liftedVal, acceptAvg, errorAvg, hpos] using hmain
  · -- total weight is 0: all averages are defined as 0
    simp [Slice.liftedVal, acceptAvg, errorAvg, hpos]

end Weighted

/-! ## Plurality decoding -/

section Plurality

variable [Fintype Label] [Nonempty Label]

/-- Vertex-wise plurality decoding: decode each vertex-oracle independently. -/
noncomputable def _root_.Slice.UniqueTester.pluralityDecodeOracle (A : Oracle n r V Label) : V → Fin n → Label :=
  fun v => pluralityDecode (n := n) (r := r) (Label := Label) (A v)

omit [Fintype V] [DecidableEq V] in
lemma _root_.Slice.UniqueTester.avg_vertexCoordError_pluralityDecodeOracle_le_one_minus_agr1
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Oracle n r V Label) (v : V) :
    avg (fun i : Fin n =>
      vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
        A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) v i)
      ≤
    1 - agr1 (n := n) (r := r) (Label := Label) (A v) := by
  classical
  -- Convert `avg_i coordError` to `avg_S setError`, then apply the main plurality bound.
  have hEq :
      avg (fun i : Fin n =>
          coordError (n := n) (r := r) (Label := Label)
            (A v) (pluralityDecode (n := n) (r := r) (Label := Label) (A v)) i)
        =
      avg (fun S : Slice n r =>
          setError (n := n) (r := r) (Label := Label)
            (A v) (pluralityDecode (n := n) (r := r) (Label := Label) (A v)) S) := by
    simpa using
      avg_coordError_eq_avg_setError (n := n) (r := r) (Label := Label) hr hrn (A v)
        (pluralityDecode (n := n) (r := r) (Label := Label) (A v))
  have hSet :
      avg (fun S : Slice n r =>
          setError (n := n) (r := r) (Label := Label)
            (A v) (pluralityDecode (n := n) (r := r) (Label := Label) (A v)) S)
        ≤
      1 - agr1 (n := n) (r := r) (Label := Label) (A v) :=
    expected_setError_plurality_le_one_minus_agr1
      (n := n) (r := r) (Label := Label) hr hrn (A v)
  simpa [vertexCoordError, pluralityDecodeOracle, hEq] using hSet

omit [Fintype V] [DecidableEq V] in
lemma _root_.Slice.UniqueTester.edgeError_pluralityDecodeOracle_le
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Oracle n r V Label) (c : Games.Unique.Constraint V Label) :
    edgeError (n := n) (r := r) (V := V) (Label := Label)
        A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c
      ≤
    (1 - agr1 (n := n) (r := r) (Label := Label) (A c.u))
      +
    (1 - agr1 (n := n) (r := r) (Label := Label) (A c.v)) := by
  classical
  have hu :
      avg (fun i : Fin n =>
        vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
          A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.u i)
        ≤
      1 - agr1 (n := n) (r := r) (Label := Label) (A c.u) :=
    avg_vertexCoordError_pluralityDecodeOracle_le_one_minus_agr1
      (n := n) (r := r) (V := V) (Label := Label) hr hrn A c.u
  have hv :
      avg (fun i : Fin n =>
        vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
          A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.v i)
        ≤
      1 - agr1 (n := n) (r := r) (Label := Label) (A c.v) :=
    avg_vertexCoordError_pluralityDecodeOracle_le_one_minus_agr1
      (n := n) (r := r) (V := V) (Label := Label) hr hrn A c.v
  unfold edgeError edgeCoordError Probability.avg
  have hsplit :
      (Finset.univ.sum fun i : Fin n =>
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
              A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.u i
            +
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
              A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.v i)
        =
      (Finset.univ.sum fun i : Fin n =>
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
            A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.u i)
        +
      (Finset.univ.sum fun i : Fin n =>
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
            A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.v i) := by
    simp [Finset.sum_add_distrib]
  have :
      (Finset.univ.sum fun i : Fin n =>
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
              A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.u i
            +
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
              A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.v i) /
          (Fintype.card (Fin n) : ℝ)
        ≤
      ((Finset.univ.sum fun i : Fin n =>
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
            A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.u i) /
          (Fintype.card (Fin n) : ℝ))
        +
      ((Finset.univ.sum fun i : Fin n =>
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
            A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.v i) /
          (Fintype.card (Fin n) : ℝ)) := by
    refine le_of_eq ?_
    simp [hsplit, add_div]
  have hsum_le :
      ((Finset.univ.sum fun i : Fin n =>
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
            A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.u i) /
          (Fintype.card (Fin n) : ℝ))
        +
      ((Finset.univ.sum fun i : Fin n =>
          vertexCoordError (n := n) (r := r) (V := V) (Label := Label)
            A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c.v i) /
          (Fintype.card (Fin n) : ℝ))
        ≤
      (1 - agr1 (n := n) (r := r) (Label := Label) (A c.u))
        +
      (1 - agr1 (n := n) (r := r) (Label := Label) (A c.v)) := by
    simpa [Probability.avg] using add_le_add hu hv
  exact le_trans this hsum_le

omit [Fintype V] [DecidableEq V] in
/-- For the plurality-decoded labeling, the acceptance probability on `c` minus the agreement
defects `(1 - agr1 (A c.u)) + (1 - agr1 (A c.v))` is at most the fraction of coordinates at which
the decoded labeling satisfies `c`. -/
lemma _root_.Slice.UniqueTester.edgeConstraintAccept_sub_agreementDefect_le_edgeConstraintSatisfied_pluralityDecodeOracle
    (hr : 0 < r) (hrn : r ≤ n)
    (A : Oracle n r V Label) (c : Games.Unique.Constraint V Label) :
    edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c
        -
      ((1 - agr1 (n := n) (r := r) (Label := Label) (A c.u))
        +
      (1 - agr1 (n := n) (r := r) (Label := Label) (A c.v)))
      ≤
    edgeConstraintSatisfied (n := n) (V := V) (Label := Label)
      (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c := by
  classical
  -- Start from `accept ≤ satisfied + edgeError`, rearrange, then weaken using the plurality bound.
  have hAccept :
      edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label)
          A c
        ≤
      edgeConstraintSatisfied (n := n) (V := V) (Label := Label)
          (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c
        +
      edgeError (n := n) (r := r) (V := V) (Label := Label)
          A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c :=
    edgeConstraintAccept_le_edgeConstraintSatisfied_add_edgeError
      (n := n) (r := r) (V := V) (Label := Label) hr hrn A
      (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c
  have hRearrange :
      edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c
          -
        edgeError (n := n) (r := r) (V := V) (Label := Label)
            A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c
        ≤
      edgeConstraintSatisfied (n := n) (V := V) (Label := Label)
          (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c :=
    (sub_le_iff_le_add).2 hAccept
  have hErr :
      edgeError (n := n) (r := r) (V := V) (Label := Label)
          A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c
        ≤
      (1 - agr1 (n := n) (r := r) (Label := Label) (A c.u))
        +
      (1 - agr1 (n := n) (r := r) (Label := Label) (A c.v)) :=
    edgeError_pluralityDecodeOracle_le (n := n) (r := r) (V := V) (Label := Label) hr hrn A c
  have hWeaken :
      edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c
          -
        ((1 - agr1 (n := n) (r := r) (Label := Label) (A c.u))
          +
        (1 - agr1 (n := n) (r := r) (Label := Label) (A c.v)))
        ≤
      edgeConstraintAccept (n := n) (r := r) (V := V) (Label := Label) A c
          -
        edgeError (n := n) (r := r) (V := V) (Label := Label)
            A (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) c := by
    -- `edgeError ≤ defect` implies `accept - defect ≤ accept - edgeError`.
    exact sub_le_sub_left hErr _
  exact le_trans hWeaken hRearrange

end Plurality

end

end

end
end Slice
